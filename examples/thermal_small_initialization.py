"""Check the sequential small-initialization escape law for width two.

Run with uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_small_initialization.py

The zero-temperature training uses signed singular coordinates and a time
change. The slow-time calculation uses the induced metric in signed singular
coordinates. Logarithmic variables retain components far below machine epsilon
relative to the leading singular value. This floating-point check takes the
inner, infinite-inverse-temperature limit through the projected equation.
"""

import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import expit

from thermal_regular_flow import physical, reduced_velocity


def trained_endpoint(g, depth, log_scale):
    """Return log skew magnitude and log smaller singular value after training."""
    singular = np.linalg.svd(g, compute_uv=False)
    sign = np.sign(np.linalg.det(g))
    half_gap = (singular[0] - sign * singular[1]) / 2
    half_sum = (singular[0] + sign * singular[1]) / 2
    trace_cosine = np.trace(g) / (2 * half_sum)
    cotangent = (g[0, 0] - g[1, 1]) / (g[0, 1] + g[1, 0])
    assert half_gap > 0 and abs(trace_cosine) < 1 and cotangent != 0
    initial = [log_scale + np.log(singular[0]), log_scale + np.log(singular[1]),
               np.arctanh(trace_cosine), np.log(abs(cotangent))]
    nu = 2 / depth
    p = 1 - nu
    powers = np.arange(depth)

    def terms(state):
        log_s, log_h, angle, log_cot = state
        s = np.exp(log_s)
        h_ratio = np.exp(log_h - log_s)
        u = s * (1 + sign * h_ratio) / 2
        v = s * (1 - sign * h_ratio) / 2
        c = np.tanh(angle)
        cos_sq = expit(2 * log_cot)
        return s, h_ratio, u, v, c, cos_sq

    def field(time, state):
        s, ratio, u, v, c, cos_sq = terms(state)
        residual = 1 - u * c
        # Artificial time has derivative N*s^(1-2/N) in physical time.
        speed = s * np.sum(ratio ** (nu * powers)) / depth
        return (residual * c - v * cos_sq,
                sign * ratio**p * (residual * c + v * cos_sq),
                speed / u * residual, -speed)

    def zero_loss(time, state):
        _, _, u, v, c, cos_sq = terms(state)
        return np.hypot(1 - u * c, v * np.sqrt(cos_sq)) - 1e-11

    zero_loss.terminal = True
    zero_loss.direction = -1
    solution = solve_ivp(field, (0, 10 * (100 - log_scale)), initial,
                         events=zero_loss, method="DOP853", rtol=2e-11, atol=2e-12,
                         max_step=1.5)
    assert solution.success and len(solution.t_events[0])
    final = solution.y_events[0][0]
    _, _, u, _, _, _ = terms(final)
    log_skew = np.log(u) + np.log(2) - np.logaddexp(final[2], -final[2])
    return np.array([log_skew, final[1]])


def projected_log_rates(state, depth, sign):
    """Compute d log|skew| and d log|small signed singular value| in slow time."""
    w, h = np.exp(state)
    t = sign * h
    r = np.hypot(1, w)
    s = 2 * r - t
    nu = 2 / depth
    q = 2 - nu
    powers = np.arange(depth)
    weight = (h / s) ** (nu * powers)
    mean_power = weight @ powers / weight.sum()
    derivative_s = (depth - 1 - mean_power) / (depth * s)
    derivative_t = mean_power / (depth * t)
    mobility_s = depth * s**q
    ratio = (h / s)**q
    share = ratio / (1 + ratio)
    angular_metric = 2 / (s**q * weight.sum() * r**2)
    ds_dw = 2 * w / r
    skew_rate = 2 / r * ((1 - share) * derivative_s + share * derivative_t) / (
        angular_metric + ds_dw**2 / (mobility_s * (1 + ratio))
    )
    # Factor out the powers of h before dividing by tiny t.
    small_rate = (mean_power / h**nu
                  - sign * depth * h**(q - 1) * derivative_s) / (1 + ratio)
    small_rate += sign * h**(q - 1) * ds_dw * w * skew_rate / (s**q * (1 + ratio))
    return np.array([skew_rate, small_rate])


def exit_time(initial, depth, sign, rho):
    """Measure Frobenius distance on the fitted surface without subtracting nearly equal ones."""
    w0, h0 = np.exp(initial)
    r0 = np.hypot(1, w0)

    def exit_ball(time, state):
        w, h = np.exp(state)
        r = np.hypot(1, w)
        delta_r = (w - w0) * (w + w0) / (r + r0)
        delta_p = delta_r - sign * (h - h0)
        return np.sqrt(2) * np.hypot(w - w0, delta_p) - rho

    exit_ball.terminal = True
    exit_ball.direction = 1
    solution = solve_ivp(lambda time, state: projected_log_rates(state, depth, sign),
                         (0, 20 - 6 * min(initial)), initial, events=exit_ball,
                         method="DOP853", rtol=1e-10, atol=1e-11, max_step=1)
    assert solution.success and len(solution.t_events[0])
    return solution.t_events[0][0]


def compare_regular_coordinates():
    """Compare to finite-difference entropy and an SVD-based metric at regular matrices."""
    for depth in (3, 5, 8):
        for sign in (-1, 1):
            w, h = 0.17, 0.22
            r = np.hypot(1, w)
            m = r - sign * h
            # Use both rank-one branches when converting back to the matrix.
            for branch in (-1, 1):
                velocity = reduced_velocity(np.array([branch * m - w, branch * m + w]), depth)
                dw = (velocity[1] - velocity[0]) / 2
                dt = w / r * dw - branch * velocity.mean()
                expected = [dw / w, dt / (sign * h)]
                actual = projected_log_rates(np.log([w, h]), depth, sign)
                assert np.allclose(expected, actual, rtol=5e-8, atol=5e-9)


def compare_ray(depth, g):
    sign = int(np.sign(np.linalg.det(g)))
    # Compare the separate rescaled training dynamics to the original four entries.
    dense = physical(0.1 * g, depth, np.inf, 0, 1000).y[:, -1].reshape(2, 2)
    assert np.linalg.norm(dense.diagonal() - 1) < 1e-9
    dense_skew = abs(dense[1, 0] - dense[0, 1]) / 2
    dense_small = np.linalg.svd(dense, compute_uv=False)[1]
    assert np.allclose(np.exp(trained_endpoint(g, depth, np.log(0.1))),
                       [dense_skew, dense_small], rtol=2e-8, atol=1e-11)

    scales = -np.log(10) * np.array([20.0, 60.0, 100.0])
    endpoints = np.array([trained_endpoint(g, depth, log_eps) for log_eps in scales])
    times = np.array([exit_time(pt, depth, sign, 0.08) for pt in endpoints])
    predicted_time_slope = 2 ** (2 / depth) / (depth - 1)
    predicted_rates = 2 ** (-2 / depth) * np.array([2 - 2 / depth, 1])
    exponent = np.diff(endpoints[:, 0]) / np.diff(scales)
    time_slopes = np.diff(times) / np.diff(-scales)
    rates = projected_log_rates(endpoints[-1], depth, sign)
    assert np.allclose(exponent[-1], 2 / depth, atol=3e-6)
    assert np.allclose(time_slopes[-1], predicted_time_slope, atol=3e-6)
    assert np.allclose(rates, predicted_rates, atol=3e-6)
    print(f"N={depth}, det sign {sign:+d}, "
          f"skew exponent {exponent[-1]:.8f}, rates {rates[0]:.8f}/{rates[1]:.8f}, "
          f"exit slope {time_slopes[-1]:.8f}, predicted {predicted_time_slope:.8f}, "
          f"T/log(1/eps) at smallest scale {times[-1] / -scales[-1]:.8f}")


if __name__ == "__main__":
    compare_regular_coordinates()
    for n in (3, 5, 8):
        for ray in (np.array([[-0.5, 1.0], [-0.3, -1.1]]),
                    np.array([[0.4, -1.2], [-0.7, 0.2]])):
            compare_ray(n, ray)
