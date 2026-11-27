"""Check the off-block Jacobian and a nonlinear departure against the dense matrix field.

Run with uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_transverse.py
"""

import numpy as np
from scipy.integrate import solve_ivp, cumulative_trapezoid

from thermal_wide_blocks import dense_drift
from thermal_singular_escape import log_solution, product


def axes(width):
    b = width - 1
    active = np.ones(b) / np.sqrt(b)
    singleton = np.eye(width)[-1]
    contrasts = []
    for k in range(1, b):
        u = np.zeros(b)
        u[:k] = 1
        u[k] = -k
        contrasts.append(u / np.linalg.norm(u))
    return [np.r_[u, 0] for u in [active, *contrasts]], singleton


def mobility(s, h, n):
    powers = np.arange(n)
    return s**(2 - 2/n) * np.sum((h/s)[..., None]**(2*powers/n), axis=-1)


def check_jacobian(w, n, beta):
    d = len(w)
    active, f = axes(d)
    rate = dense_drift(w, n, beta)
    error = 0.0
    for u in active:
        signed_w, v = u @ w @ u, f @ w @ f
        dw, dv = u @ rate @ u, f @ rate @ f
        g, k = w[0, 0] - 1, w[-1, -1] - 1
        for tau in [-1, 1]:
            axis = np.outer(u, f) + tau*np.outer(f, u)
            step = 2e-5
            dense = (dense_drift(w + step*axis, n, beta)
                     - dense_drift(w - step*axis, n, beta)) / (2*step)
            if abs(v - tau*signed_w) > 1e-8:
                predicted = ((dv - tau*dw + mobility(abs(signed_w), abs(v), n)*(k - tau*g))
                             / (v - tau*signed_w))
            else:
                # At a crossing (1) divides by zero. Test the claimed invariant line.
                predicted = np.sum(dense*axis) / np.sum(axis*axis)
            error = max(error, np.linalg.norm(dense - predicted*axis)
                        / max(1, np.linalg.norm(dense)))
    assert error < 2e-7, error
    return error


def departure_time(w, n, beta):
    d = len(w)
    active, f = axes(d)
    e = active[0]
    angle = 0.004
    basis = np.column_stack([e, f])
    rot = np.array([[np.cos(angle), -np.sin(angle)],
                    [np.sin(angle), np.cos(angle)]])
    orthogonal = np.eye(d) + basis @ (rot - np.eye(2)) @ basis.T
    perturbed = orthogonal @ w @ orthogonal.T
    assert np.linalg.norm(w - perturbed) < 0.06

    def field(t, vector):
        blocks = vector.reshape(2, d, d)
        return np.stack([dense_drift(block, n, beta) for block in blocks]).ravel()

    def departure(t, vector):
        first, second = vector.reshape(2, d, d)
        return np.linalg.norm(first - second) - 0.2

    departure.direction = 1
    departure.terminal = True
    result = solve_ivp(field, [0, 12], np.stack([w, perturbed]).ravel(), events=departure,
                       method="DOP853", rtol=2e-9, atol=2e-11)
    assert result.success and len(result.t_events[0]) == 1
    return result.t_events[0][0]


def check_rates(d, n, beta):
    b = d - 1
    length = b - 1
    alpha = 2/n
    c_rate = alpha*(n-1)*d*(d-1)/(2*beta*(length**alpha + length))
    times = np.geomspace(1.0, 1e5, 1201)
    x, c, log_h, _ = log_solution(b, n, beta, times)
    h = np.exp(log_h)
    error = 0.0
    for sign, scale, s in [(1, length, length*c + b*x), (-1, 1, c)]:
        for tau in [-1, 1]:
            gap = -h - tau*sign*s
            angular = mobility(s, h, n)*(-1 - h - tau*(x-1)) / gap
            log_amplitude = (cumulative_trapezoid(angular, times, initial=0)
                             + np.log(abs(gap / gap[0])))
            tail = log_amplitude[-1] / times[-1]**(1/alpha)
            predicted = tau*sign*alpha*scale**(1-alpha)*c_rate**((1-alpha)/alpha)
            error = max(error, abs(tail/predicted - 1))
    assert error < 0.002, error
    return error


if __name__ == "__main__":
    for width, depth, beta in [(3, 2, 1.0), (4, 3, 0.9), (5, 5, 1.5)]:
        initial = product(0.4, 0.6, 0.7, width - 1)
        crossing = product(0.4, 0.6, 0.6, width - 1)
        error = max(check_jacobian(w, depth, beta) for w in [initial, crossing])
        exit_time = departure_time(initial, depth, beta)
        rate_error = check_rates(width, depth, beta)
        print(f"d={width}, N={depth}: dense Jacobian discrepancy={error:.2g}, "
              f"distance 0.2 crossed at t={exit_time:.6f}, "
              f"late log-rate relative error={rate_error:.2g}")
