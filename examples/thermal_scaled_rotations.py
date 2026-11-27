"""Check first-passage times against the full matrix ODE and replay late escape.

Run with uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_scaled_rotations.py
"""

import numpy as np
from scipy.integrate import quad, solve_ivp


ROTATION = np.array([[0.0, -1.0], [1.0, 0.0]])


def matrix_velocity(flat, depth, beta):
    """Use the spectral entropy and the balanced mobility in a dense SVD."""
    matrix = flat.reshape(2, 2)
    left, singular, right_t = np.linalg.svd(matrix)
    powers = np.arange(depth)
    roots = singular ** (2 / depth)
    terms = roots[0] ** powers * roots[1] ** (depth - 1 - powers)
    probability = terms / terms.sum()
    means = np.array([probability @ powers, probability @ (depth - 1 - powers)])
    entropy_derivatives = means / (depth * singular)
    loss = np.diag(matrix.diagonal() - 1)
    force = np.diag(entropy_derivatives / beta) - left.T @ loss @ right_t.T
    mobility = np.full((2, 2), terms.sum())
    np.fill_diagonal(mobility, depth * singular ** (2 - 2 / depth))
    return (left @ (mobility * force) @ right_t).ravel()


def full_matrix_passage(depth, beta, x0, y0, level, predicted_time):
    def reached_level(time, flat):
        return np.sign(y0) * (flat[2] - flat[1]) / 2 - level

    reached_level.terminal = True
    reached_level.direction = 1
    initial = (x0 * np.eye(2) + y0 * ROTATION).ravel()
    result = solve_ivp(
        lambda time, flat: matrix_velocity(flat, depth, beta),
        (0, 2 * predicted_time + 10),
        initial,
        events=reached_level,
        method="Radau",
        rtol=1e-9,
        atol=1e-11,
    )
    assert result.success and len(result.t_events[0]) == 1
    assert np.max(np.abs(result.y[0] - result.y[3])) < 1e-7
    assert np.max(np.abs(result.y[1] + result.y[2])) < 1e-7
    return result.t_events[0][0]


def check_passage(depth, x0, y0, level):
    k = (depth - 1) / 2
    coefficient = quad(lambda v: (1 + v**2) ** (1 / depth) / v, abs(y0), level)[0] / k
    errors = []
    for beta in (30, 100, 300):
        time = full_matrix_passage(depth, beta, x0, y0, level, beta * coefficient)
        errors.append(abs(time / beta - coefficient))
    assert errors[-1] < errors[0] / 5
    print(f"N={depth}, scaled passage-time errors", *(f"{error:.6g}" for error in errors))


def check_escape(depth):
    """Integrate the scalar w equation and the clock in log displacement."""
    beta, v0, x0 = 3.0, 0.6, -0.3
    k = (depth - 1) / 2
    ell = depth * beta / k

    def rhs(u, state):
        w, _ = state
        v = v0 * np.exp(u)
        x = 1 + w / v**2
        radius_sq = x**2 + v**2
        return v**2 - (ell * radius_sq - 3) * w, (beta / k) * radius_sq ** (1 / depth)

    # A late finite interval avoids dependence on the size of the early time offset.
    levels = np.array([100.0, 200.0])
    grid = np.log(levels / v0)
    result = solve_ivp(
        rhs, (0, grid[-1]), [v0**2 * (x0 - 1), 0], t_eval=grid,
        method="Radau", rtol=1e-10, atol=1e-12,
    )
    assert result.success
    w, time = result.y
    slope = np.diff(levels ** (2 / depth))[0] / np.diff(time)[0]
    relative_errors = abs(w[-1] * ell - 1), abs(slope / ((2 / depth) * k / beta) - 1)
    assert max(relative_errors) < 1e-4
    print(f"N={depth}, late residual and growth errors", *(f"{error:.6g}" for error in relative_errors))


if __name__ == "__main__":
    for n, x, y in [(2, -0.8, 0.4), (3, 2, -0.6), (5, 0.3, 0.8)]:
        check_passage(n, x, y, 1.5)
        check_escape(n)
