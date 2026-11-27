"""Numerical checks of the depth-two diagonal completion law. Requires NumPy."""

from math import erf, sqrt

import numpy as np


def balanced_factors(draws):
    left, singular_values, right_t = np.linalg.svd(draws)
    return left * np.sqrt(singular_values)[:, None, :], (
        right_t.transpose(0, 2, 1) * np.sqrt(singular_values)[:, None, :]
    )


def product(rows, cols):
    # The rows of cols are the columns of the second factor.
    return rows @ cols.transpose(0, 2, 1)


def gradient_flow(state):
    rows, cols = state
    residual = (1 - np.sum(rows * cols, axis=-1))[:, :, None]
    return np.stack((residual * cols, residual * rows))


def positive_endpoint_entry(draws, determinants):
    """Evaluate C for positive determinants, using r² - y² = z² + det G."""
    z = (draws[:, 1, 0] + draws[:, 0, 1]) / 2
    return z / np.hypot(z, np.sqrt(determinants))


def integrate_factors(rows, cols, eps, step=0.02):
    state = np.stack((rows, cols)) * np.sqrt(eps)
    for _ in range(round(40 / step)):
        k1 = gradient_flow(state)
        k2 = gradient_flow(state + step * k1 / 2)
        k3 = gradient_flow(state + step * k2 / 2)
        k4 = gradient_flow(state + step * k3)
        state += step * (k1 + 2 * k2 + 2 * k3 + k4) / 6
    return state


def endpoint_factors(rows, cols, eps):
    sums, differences = rows + cols, rows - cols
    s2 = np.sum(sums**2, axis=-1, keepdims=True)
    d2 = np.sum(differences**2, axis=-1, keepdims=True)
    scale = np.sqrt((2 + np.sqrt(4 + eps**2 * s2 * d2)) / s2)
    final_sum, final_diff = scale * sums, eps / scale * differences
    return (final_sum + final_diff) / 2, (final_sum - final_diff) / 2


def check_finite_scale(draws):
    rows, cols = balanced_factors(draws)
    eps = 1e-3
    state = integrate_factors(rows, cols, eps)
    expected = product(*endpoint_factors(rows, cols, eps))
    error = np.max(np.abs(product(*state) - expected))
    assert error < 1e-7, error
    return error


def negative_determinant_coefficient(draws):
    """Predict -det(W_infinity)/eps² from the initial product alone."""
    diagonal_difference = draws[:, 0, 0] - draws[:, 1, 1]
    off_diagonal_sum = draws[:, 0, 1] + draws[:, 1, 0]
    sine = off_diagonal_sum / np.hypot(diagonal_difference, off_diagonal_sum)
    return -np.linalg.det(draws) * sine**2


def half_chi_square_distance(values):
    """Kolmogorov distance from the CDF of chi-square(1)/2."""
    ordered = np.sort(values)
    count = len(ordered)
    theory = np.fromiter((erf(sqrt(value)) for value in ordered), dtype=float, count=count)
    grid = np.arange(count) / count
    return max(np.max(theory - grid), np.max(grid + 1 / count - theory))


def check_negative_determinant(draws):
    # The second example has a reflection axis close to a coordinate axis.
    cases = np.concatenate((draws[:30], [[[1, 2], [1, -1]], [[1, 0], [1e-4, -2]]]))
    rows, cols = balanced_factors(cases)
    predicted = negative_determinant_coefficient(cases)
    errors = []
    for eps in (0.02, 0.3, 1.0, 4.0):
        left, right = integrate_factors(rows, cols, eps, step=min(0.005, 0.01 / eps))
        np.testing.assert_allclose(np.diagonal(product(left, right), axis1=1, axis2=2),
                                   1.0, rtol=0, atol=2e-11)
        # Multiplying the factor determinants avoids subtracting two nearly
        # equal order-one entries in the determinant of the trained product.
        measured = -np.linalg.det(left) * np.linalg.det(right) / eps**2
        errors.append(np.max(np.abs(measured / predicted - 1)))
    assert max(errors) < 1e-7, errors
    print(f"Negative determinant, factor-flow relative error over four scales: {max(errors):.2e}")

    # Exact input factors keep the zero row sum exact in floating point.
    # Their product has rows (5,3), (-3,-2) and determinant -1.
    right = np.array([[[2., 1.], [1., 1.]]])
    left = right * np.array([1., -1.])[None, :, None]
    aligned_initial = product(left, right)
    assert negative_determinant_coefficient(aligned_initial)[0] == 0
    aligned_endpoint = product(*integrate_factors(left, right, 0.3))[0]
    np.testing.assert_allclose(aligned_endpoint, np.diag([1., 0.]), rtol=0, atol=2e-13)
    print("Exactly aligned negative determinant, factor flow reaches diag(1,0).")

    rows, cols = balanced_factors(draws)
    eps = 1.0
    left, right = endpoint_factors(rows, cols, eps)
    measured = -np.linalg.det(left) * np.linalg.det(right) / eps**2
    predicted = negative_determinant_coefficient(draws)
    np.testing.assert_allclose(measured, predicted, rtol=1e-7, atol=2e-12)

    ks = half_chi_square_distance(measured)
    assert ks < 0.015, ks
    print(f"Negative determinant, empirical CDF distance for the fitted determinant: {ks:.5f}")

    eps = 0.01
    endpoint = product(*endpoint_factors(rows, cols, eps))
    sigma_min = np.linalg.svd(endpoint, compute_uv=False)[:, 1]
    ks = half_chi_square_distance(2 * sigma_min / eps**2)
    assert ks < 0.015, ks
    print(f"Negative determinant, small-scale singular-value CDF distance: {ks:.5f}")

    # Compare direct singular values to Z/2 on fixed rays as eps shrinks.
    rows, cols = balanced_factors(cases[:-1])
    target = negative_determinant_coefficient(cases[:-1]) / 2
    errors = []
    for eps in (0.1, 0.03, 0.01):
        endpoint = product(*endpoint_factors(rows, cols, eps))
        sigma_min = np.linalg.svd(endpoint, compute_uv=False)[:, 1]
        errors.append(np.max(np.abs(sigma_min / eps**2 - target)))
    assert errors[-1] < errors[0] / 50 and errors[-1] < 2e-3, errors
    print(f"Scaled smaller singular value, max absolute errors: {errors[0]:.2e}, "
          f"{errors[1]:.2e}, {errors[2]:.2e}")


def main():
    rng = np.random.default_rng(20261127)
    draws = rng.normal(size=(100000, 2, 2))
    error = check_finite_scale(draws[:32])
    print(f"Factor ODE versus finite-scale endpoint, maximum error: {error:.2e}")

    rows, cols = balanced_factors(draws)
    sums = rows + cols
    units = sums / np.linalg.norm(sums, axis=-1, keepdims=True)
    c = np.sum(units[:, 0] * units[:, 1], axis=1)
    determinants = np.linalg.det(draws)
    pos = determinants > 0

    direct = positive_endpoint_entry(draws[pos], determinants[pos])
    positive_error = np.max(np.abs(c[pos] - direct))
    atom_error = np.max(np.abs(np.abs(c[~pos]) - 1))
    assert positive_error < 1e-8 and atom_error < 1e-10
    reflection_signs = np.sign(draws[~pos, 0, 1] + draws[~pos, 1, 0])
    np.testing.assert_array_equal(np.sign(c[~pos]), reflection_signs)
    print(f"Positive determinant SVD versus entry formula: {positive_error:.2e}")
    print(f"Negative determinant distance from the two atoms: {atom_error:.2e}")

    # For this positive definite input, r and y round to the same float.
    small = 2.0**-40
    near_singular = np.array([[[1.0, small], [small, 2 * small**2]]])
    near_entry = positive_endpoint_entry(near_singular, np.linalg.det(near_singular))[0]
    np.testing.assert_allclose(near_entry, 1 / np.sqrt(2), rtol=1e-12, atol=0)
    print(f"Nearly singular positive determinant, predicted entry: {near_entry:.12f}")

    ordered = np.sort(c[pos])
    count = len(ordered)
    theory = 0.5 + ordered / np.sqrt(2 * (1 + ordered**2))
    grid = np.arange(count) / count
    ks = max(np.max(theory - grid), np.max(grid + 1 / count - theory))
    fraction = np.mean(c[~pos] > 0)
    assert ks < 0.015 and abs(fraction - 0.5) < 0.015
    print(f"Positive determinant draws: {count}; empirical CDF distance: {ks:.5f}")
    print(f"Negative determinant draws: {len(c)-count}; fraction at +1: {fraction:.5f}")
    check_negative_determinant(draws[~pos])


if __name__ == "__main__":
    main()
