"""Replay the fixed-temperature width-two, depth-two classification.

Run with uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_fixed_two.py
"""

import numpy as np
from scipy.integrate import solve_ivp

from thermal_scaled_rotations import matrix_velocity


def coordinates(matrix):
    return np.array([np.trace(matrix) / 2, (matrix[0, 0] - matrix[1, 1]) / 2,
                     (matrix[0, 1] + matrix[1, 0]) / 2, (matrix[1, 0] - matrix[0, 1]) / 2])


def matrix_from(values):
    x, y, p, w = values
    return np.array([[x + y, p - w], [p + w, x - y]])


def coordinate_velocity(time, values, k):
    x, y, p, w = values
    ell = 2 * max(np.hypot(x, w), np.hypot(y, p))
    diagonal_rate = (k - 4 * y**2) / ell
    symmetric_rate = (k + 4 * x * (1 - x)) / ell
    return [ell * (1 - x) + diagonal_rate * x, (symmetric_rate - ell) * y,
            symmetric_rate * p, diagonal_rate * w]


def check_field():
    rng = np.random.default_rng(89272)
    worst = 0.0
    for g in rng.normal(size=(1000, 2, 2)):
        k = np.exp(rng.uniform(-2, 2))
        dense = matrix_velocity(g.ravel(), 2, 1 / k).reshape(2, 2)
        reduced = matrix_from(coordinate_velocity(0, coordinates(g), k))
        worst = max(worst, np.linalg.norm(dense - reduced))
    assert worst < 1e-11
    print(f"1000 full-rank velocities, largest Frobenius error {worst:.2g}")


def dense_solution(g, k, times):
    result = solve_ivp(lambda t, flat: matrix_velocity(flat, 2, 1 / k),
                       (0, times[-1]), g.ravel(), t_eval=times,
                       method="Radau", rtol=2e-10, atol=1e-12)
    assert result.success
    return result.y.T.reshape(-1, 2, 2)


def check_escape(g, k):
    _, _, p0, w0 = coordinates(g)
    det = np.linalg.det(g)
    if det > 0:
        a, b = p0 / np.hypot(p0, np.sqrt(det)), np.sign(w0)
    else:
        a, b = np.sign(p0), w0 / np.hypot(w0, np.sqrt(-det))
    expected = k / 2 * np.array([[0, a - b], [a + b, 0]])
    times = np.array([200, 600])
    trajectory = dense_solution(g, k, times)
    for t, w in zip(times, trajectory):
        ell = np.linalg.norm(w, ord="nuc")
        x, y, _, _ = coordinates(w)
        direction_error = np.linalg.norm(w / t - expected)
        loss_ratio = ((x - 1)**2 + y**2) * ell**4 / k**2
        assert abs(loss_ratio - 1) < 0.002
    assert direction_error < max(0.03, k * 0.006)
    print(f"escape det={det:+.3f}, k={k:g}, T=600, matrix-rate error "
          f"{direction_error:.5f}, normalized loss {loss_ratio:.6f}")


def check_bounded(values, k):
    values = np.asarray(values, dtype=float)
    g = matrix_from(values)
    x0, y0, p0, w0 = values
    det = np.linalg.det(g)
    if det > 0:
        x = (1 + np.sign(x0) * np.sqrt(1 + k)) / 2
        predicted = [x, 0, abs(x) * p0 / np.hypot(p0, np.sqrt(det)), 0]
    else:
        if k > 4:
            apos, bneg = 1 + np.sqrt(k) / 2, -1 + np.sqrt(k) / 2
        else:
            apos, bneg = (1 + np.sqrt(1 + 2 * k)) / 2, 0
        predicted = [(apos - bneg) / 2, np.sign(y0) * (apos + bneg) / 2, 0,
                     w0 * np.sqrt(apos * bneg / (w0**2 - det))]

    # Exact invariant subspaces can be transversely unstable. Compare the early
    # interval to the ambient ODE, then keep the vanishing coordinate exact.
    dense = dense_solution(g, k, [1.5])[0]
    times = [1.5, 10000 if k == 4 else 100]
    if det > 0:
        solution = solve_ivp(lambda t, state: coordinate_velocity(t, state, k),
                             (0, times[-1]), values, t_eval=times, method="Radau",
                             rtol=3e-11, atol=1e-13)
        sampled = solution.y.T
    else:
        # Near a rank-one limit, floating-point cancellation in det W can put
        # the state on the opposite determinant component. Use logs of the two
        # positive magnitudes for the late-time integration.
        def log_field(time, logs):
            apos, bneg = np.exp(logs)
            entropy = k / (apos + bneg)
            return [2 * (1 - apos) + entropy, -2 * (1 + bneg) + entropy]

        initial = np.log([abs(y0) + x0, abs(y0) - x0])
        solution = solve_ivp(log_field, (0, times[-1]), initial, t_eval=times,
                             method="Radau", rtol=3e-11, atol=1e-13)
        apos, bneg = np.exp(solution.y)
        sampled = np.column_stack(((apos - bneg) / 2, np.sign(y0) * (apos + bneg) / 2,
                                   np.zeros_like(apos),
                                   w0 * np.sqrt(apos * bneg / (w0**2 - det))))
    assert solution.success
    assert np.linalg.norm(coordinates(dense) - sampled[0]) < 2e-8
    error = np.linalg.norm(sampled[-1] - predicted)
    assert error < (0.01 if k == 4 else 1e-7)
    print(f"bounded det={det:+.3f}, k={k:g}, T={times[-1]}, endpoint error {error:.5g}")


if __name__ == "__main__":
    check_field()
    for ray, k in (([[-0.5, 1.0], [-0.3, -1.1]], 0.8),
                   ([[0.4, -1.2], [-0.7, 0.2]], 1.3),
                   ([[0.1, 1.3], [1.3, -0.3]], 1.4)):
        check_escape(np.array(ray), k)
    check_bounded([1.2, 0.25, 0.45, 0], 1.5)
    check_bounded([-1.2, -0.25, 0.45, 0], 1.5)
    for k in (2.0, 4.0, 7.0):
        check_bounded([0.2, -1.6, 0, 0.45], k)
