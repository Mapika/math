"""Compare full four-coordinate dynamics with the reduced entropy flow.

Run with uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_regular_flow.py
"""

import numpy as np
from scipy.integrate import solve_ivp

from thermal_scaled_rotations import matrix_velocity


OFF_DIAGONAL = np.array([[[0.0, 1.0], [0.0, 0.0]], [[0.0, 0.0], [1.0, 0.0]]])


def fitted(entries):
    return np.eye(2) + np.einsum("i,ijk->jk", entries, OFF_DIAGONAL)


def restricted_entropy(entries, depth):
    a, b = entries
    r = np.hypot(1, (a - b) / 2)
    m = abs((a + b) / 2)
    roots = np.array([r + m, abs(r - m)]) ** (2 / depth)
    powers = np.arange(depth)
    return np.log(np.sum(roots[0] ** powers * roots[1] ** (depth - 1 - powers))) / 2


def reduced_velocity(entries, depth):
    # Assemble the restricted metric directly, without the full ODE's diagonal correction.
    left, singular, right_t = np.linalg.svd(fitted(entries))
    roots = singular ** (2 / depth)
    powers = np.arange(depth)
    mobility = np.array([[np.sum(x**powers * y**(depth - 1 - powers))
                          for y in roots] for x in roots])
    frames = left.T @ OFF_DIAGONAL @ right_t.T
    metric = np.einsum("aij,bij->ab", frames / mobility, frames)
    step = 1e-5
    gradient = np.array([
        (restricted_entropy(entries + u * step, depth)
         - restricted_entropy(entries - u * step, depth)) / (2 * step)
        for u in np.eye(2)
    ])
    return np.linalg.solve(metric, gradient)


def physical(matrix, depth, beta, start, end, event=None):
    result = solve_ivp(
        lambda time, value: matrix_velocity(value, depth, beta),
        (start, end), matrix.ravel(), events=event, method="Radau", rtol=2e-10, atol=2e-12,
    )
    assert result.success
    return result


def compare(depth, initial):
    rho = 0.08
    entry_time = 10
    zero = physical(initial, depth, np.inf, 0, 70)
    endpoint = zero.y[:, -1].reshape(2, 2)
    assert np.linalg.norm(endpoint.diagonal() - 1) < 1e-10
    start_entries = endpoint[[0, 1], [1, 0]]

    def reduced_exit(time, entries):
        return np.linalg.norm(entries - start_entries) - rho

    reduced_exit.terminal = True
    reduced_exit.direction = 1
    slow = solve_ivp(lambda time, entries: reduced_velocity(entries, depth),
                     (0, 100), start_entries, events=reduced_exit, rtol=1e-10, atol=1e-12)
    assert slow.success and len(slow.t_events[0]) == 1
    tau = slow.t_events[0][0]

    def exit_ball(time, flat):
        return np.linalg.norm(flat.reshape(2, 2) - endpoint) - rho

    exit_ball.terminal = True
    exit_ball.direction = 1
    discrepancies = []
    for beta in (300, 900, 2700):
        entry = physical(initial, depth, beta, 0, entry_time).y[:, -1].reshape(2, 2)
        assert np.linalg.norm(entry - endpoint) < rho / 2
        orbit = physical(entry, depth, beta, entry_time, 2 * beta * tau, exit_ball)
        assert len(orbit.t_events[0]) == 1
        discrepancies.append(orbit.t_events[0][0] - beta * tau)
    scaled = abs(np.array(discrepancies)) / np.array([300, 900, 2700])
    assert scaled[-1] < scaled[0] / 4
    print(f"N={depth}, det(P)={np.linalg.det(endpoint):.4f}, tau={tau:.6f}, "
          "physical time minus beta*tau:", *(f"{v:.4f}" for v in discrepancies))


if __name__ == "__main__":
    assert np.linalg.norm(reduced_velocity(np.array([0.45, 0.45]), 2)) < 1e-8
    assert np.linalg.norm(reduced_velocity(np.array([0.45, 0.45]), 3)) > 1e-3
    for n, matrix in [(2, [[0.85, 0.7], [-0.2, 1.1]]),
                      (3, [[1.04, 1.4], [1.05, 0.97]]),
                      (5, [[0.9, 0.05], [0.7, 1.1]])]:
        compare(n, np.array(matrix))
