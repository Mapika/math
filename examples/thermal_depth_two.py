"""Replay the depth-two clock against SVD factor endpoints and the full thermal ODE.

Run with uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_depth_two.py
"""

import numpy as np
from scipy.optimize import brentq

from thermal_regular_flow import physical, reduced_velocity


def ray_parameters(g):
    x = np.trace(g) / 2
    y = (g[0, 0] - g[1, 1]) / 2
    z = (g[0, 1] + g[1, 0]) / 2
    skew = (g[1, 0] - g[0, 1]) / 2
    det = np.linalg.det(g)
    if det > 0:
        denom = np.sqrt(z**2 + det)
        amplitude = abs(skew) * denom / np.hypot(x, skew)
        return amplitude, np.array([z / denom, np.sign(skew)])
    amplitude = abs(z) / np.hypot(y, z) * np.sqrt(skew**2 - det)
    return amplitude, np.array([np.sign(z), skew / np.sqrt(skew**2 - det)])


def position(v, direction):
    r = np.hypot(1, v)
    return direction * [r, v]


def completion(position):
    p, w = position
    return np.array([[1, p - w], [p + w, 1]])


def exact_factor_fit(g, scale):
    left, values, vt = np.linalg.svd(g)
    a = left * np.sqrt(values)
    b = vt.T * np.sqrt(values)
    sums, diffs = a + b, a - b
    ns = np.sum(sums**2, axis=1)
    nd = np.sum(diffs**2, axis=1)
    weights = np.sqrt((2 + np.sqrt(4 + scale**2 * ns * nd)) / ns)[:, None]
    ss, dd = weights * sums, scale * diffs / weights
    return (ss + dd) @ (ss - dd).T / 4


def primitive(v):
    r = np.hypot(1, v)
    return 2 * (r + np.log(v) - np.log1p(r))


def crossing(v0, direction, radius):
    def residual(v):
        delta = v - v0
        delta_r = delta * (v + v0) / (np.hypot(1, v) + np.hypot(1, v0))
        return np.sqrt(2) * np.linalg.norm(direction * [delta_r, delta]) - radius

    upper = max(2, 2 * (1 + radius + v0))
    while residual(upper) < 0:
        upper *= 2
    return brentq(residual, v0, upper, xtol=1e-14)


def check_ray(g):
    amplitude, direction = ray_parameters(g)
    radius = 0.24
    for scale in (0.04, 0.4, 1.8):
        v = scale * amplitude
        pos = position(v, direction)
        matrix = completion(pos)
        assert np.allclose(matrix, exact_factor_fit(g, scale), rtol=2e-12, atol=2e-12)
        a, b = matrix[0, 1], matrix[1, 0]
        da, db = reduced_velocity(np.array([a, b]), 2)
        expected = direction * [v / np.hypot(1, v), 1] * (v / (2 * np.hypot(1, v)))
        assert np.allclose([(da + db) / 2, (db - da) / 2], expected, atol=5e-9)

    scale = 0.4
    v0 = amplitude * scale
    endpoint = completion(position(v0, direction))
    tau = primitive(crossing(v0, direction, radius)) - primitive(v0)
    entry_time = 16
    unperturbed = physical(scale * g, 2, np.inf, 0, entry_time)
    assert np.linalg.norm(unperturbed.y[:, -1] - endpoint.ravel()) < radius / 4

    def exit_ball(time, flat):
        return np.linalg.norm(flat - endpoint.ravel()) - radius

    exit_ball.terminal = True
    exit_ball.direction = 1
    betas = np.array([200, 600, 1800])
    time_errors = []
    for beta in betas:
        entry = physical(scale * g, 2, beta, 0, entry_time).y[:, -1]
        assert np.linalg.norm(entry - endpoint.ravel()) < radius / 2
        solution = physical(entry, 2, beta, entry_time, 2 * beta * tau + entry_time, exit_ball)
        assert len(solution.t_events[0]) == 1
        time_errors.append(solution.t_events[0][0] - beta * tau)
    scaled_errors = np.abs(time_errors) / betas
    assert scaled_errors[-1] < scaled_errors[0] / 4

    constant = primitive(crossing(0, direction, radius)) - 2 - 2 * np.log(amplitude / 2)
    for tiny in (1e-8, 1e-40):
        tau_tiny = primitive(crossing(tiny * amplitude, direction, radius)) - primitive(tiny * amplitude)
        assert abs(tau_tiny - 2 * np.log(1 / tiny) - constant) < 2e-7
    print(f"det sign {int(np.sign(np.linalg.det(g))):+d}, "
          f"tau={tau:.6f}, centered constant={constant:.6f}, physical exit errors:",
          *(f"{value:.5f}" for value in time_errors))


if __name__ == "__main__":
    for ray in (np.array([[-0.5, 1.0], [-0.3, -1.1]]),
                np.array([[0.4, -1.2], [-0.7, 0.2]]),
                np.array([[0.1, 1.3], [1.3, -0.3]])):
        check_ray(ray)
