"""Compare a dense entropy flow with wider escaping-block predictions.

Run with uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_wide_blocks.py
"""

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import block_diag


def complex_structure(size):
    j = np.kron(np.eye(size // 2), [[0.0, -1.0], [1.0, 0.0]])
    orthogonal, _ = np.linalg.qr(np.random.default_rng(100 + size).normal(size=(size, size)))
    return orthogonal @ j @ orthogonal.T


def block_matrix(x, y, h, j, count):
    return block_diag(x * np.eye(len(j)) + y * j, -h * np.eye(count))


def dense_drift(w, depth, beta):
    """Evaluate the original matrix equation via a full SVD and all singular pairs."""
    left, s, vt = np.linalg.svd(w)
    alpha = 2 / depth
    powers = np.arange(depth)
    mobility = np.empty((len(s), len(s)))
    log_derivatives = np.zeros(len(s))
    for i, value in enumerate(s):
        mobility[i, i] = depth * value ** (2 - alpha)
        for j in range(i + 1, len(s)):
            weights = value ** (alpha * (depth - 1 - powers)) * s[j] ** (alpha * powers)
            mobility[i, j] = mobility[j, i] = np.sum(weights)
            mean = weights @ powers / np.sum(weights)
            log_derivatives[i] += depth - 1 - mean
            log_derivatives[j] += mean
    loss_gradient = np.diag(w.diagonal() - 1)
    entropy_drift = np.diag(s ** (1 - alpha) * log_derivatives)
    return left @ (entropy_drift / beta - mobility * (left.T @ loss_gradient @ vt.T)) @ vt


def reduced(b, m, n, beta, times):
    alpha = 2 / n
    k = (n - 1) * ((b - 1) / 2 + m)
    ell = (n - 1) * (m - 1) / 2
    powers = np.arange(n)
    exponential = n == 2 and m == 1
    initial = [-0.65, np.log(0.8), np.log(0.7)]

    def field(u, state):
        t = np.expm1(u)
        observed, log_y, stored_h = state
        h = np.exp(stored_h - 2 * t if exponential else stored_h)
        norm = np.exp(n * u)
        x = 1 + observed / norm
        r = np.hypot(x, np.exp(log_y))
        z = (h / r)**alpha
        psi = (powers[1:] @ (z ** (powers[1:] - 1))) / np.sum(z**powers)
        radial = (k - m * z * psi) / (beta * r**alpha)
        if exponential:
            log_h_rate = -2 * h + b / (beta * (r + h))
        else:
            inner = ell / h**alpha if ell else 0.0
            log_h_rate = -n * h**(1-alpha) * (1+h) + (inner + b * psi / r**alpha) / beta
        return [n * observed + (1+t) * (-n * r**(2-alpha) * observed + radial * (norm + observed)),
                (1+t) * radial, (1+t) * log_h_rate]

    def jacobian(u, state):
        # Once h is exponentially tiny, its derivative can vanish numerically.
        # Keep derivative probes local in the logarithmic coordinates.
        steps = 2e-6 * np.maximum(abs(state), 1)
        return np.column_stack([(np.asarray(field(u, state+step)) - field(u, state-step))
                                / (2*steps[i]) for i, step in enumerate(np.diag(steps))])

    us = np.log1p(times)
    sol = solve_ivp(field, (0, us[-1]), initial, t_eval=us, method="Radau",
                    rtol=8e-10, atol=2e-12, max_step=0.12, jac=jacobian)
    assert sol.success and len(sol.t) == len(times)
    dx = sol.y[0] * np.exp(-n * us)
    y = np.exp(sol.y[1])
    log_h = sol.y[2] - 2 * times if exponential else sol.y[2]
    return dx, y, log_h, sol.y[2]


def check(b, m, n, beta):
    d = b + m
    times = np.array([1.5, 1e4, 1e6])
    j = complex_structure(b)
    initial = block_matrix(0.35, 0.8, 0.7, j, m)
    dense = solve_ivp(lambda t, flat: dense_drift(flat.reshape(d, d), n, beta).ravel(),
                      (0, times[0]), initial.ravel(), method="DOP853", rtol=2e-11, atol=3e-13)
    assert dense.success
    dx, y, log_h, stored_h = reduced(b, m, n, beta, times)
    early = block_matrix(1 + dx[0], y[0], np.exp(log_h[0]), j, m)
    error = np.linalg.norm(early - dense.y[:, -1].reshape(d, d))
    assert error < 1e-8
    alpha = 2 / n
    k = (n - 1) * ((b - 1) / 2 + m)
    r = np.hypot(1+dx, y)
    slope = (r[-1]**alpha - r[-2]**alpha) / (times[-1] - times[-2])
    assert abs(slope / (alpha*k/beta) - 1) < 0.001
    assert abs(r[-1]**2 * dx[-1] - k/(n*beta)) < 0.001
    if m > 1:
        hstar = (np.sqrt(1+2*(m-1)*(n-1)/(n*beta)) - 1) / 2
        statistic = np.exp(log_h[-1])
        label = "h"
        target = hstar
    elif n > 2:
        p = 1-alpha
        statistic = np.exp(-p * log_h[-1]) / times[-1]
        label = "h^(-p)/t"
        target = p*n/(1+p*b/(alpha*k))
        hstar = 0
    else:
        statistic = (stored_h[-1] - stored_h[-2]) / np.log(times[-1] / times[-2])
        label = "centered log h slope"
        target = b/k
        hstar = 0
    assert abs(statistic / target - 1) < 0.002
    loss = (b * dx[-1]**2 + m * (1+np.exp(log_h[-1]))**2) / 2
    assert abs(loss - m*(1+hstar)**2/2) < 0.001
    print(f"b={b}, m={m}, N={n}, beta={beta:g}, dense error={error:.2g}, "
          f"loss={loss:.7f}, {label}={statistic:.7f} (target {target:.7f})")


if __name__ == "__main__":
    for case in [(2,1,2,1.2), (2,1,3,0.8), (4,1,5,1.5), (2,2,4,1.2), (2,3,2,0.9)]:
        check(*case)
