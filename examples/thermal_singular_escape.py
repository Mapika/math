"""Replay the all-width construction for singular escape at fixed temperature.

Run with uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_singular_escape.py
"""

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import block_diag

from thermal_wide_blocks import dense_drift


def product(x, c, h, b):
    # a = (b-1)c + b*x and P is the projection onto the constant vector.
    return block_diag((x + c) * np.ones((b, b)) - c * np.eye(b), -h)


def log_solution(b, n, beta, times):
    length = b - 1
    alpha = 2 / n
    powers = np.arange(n)
    exponential = n == 2

    def psi(z):
        return (powers[1:] @ z**(powers[1:] - 1)) / sum(z**powers)

    def field(u, state):
        time = np.expm1(u)
        correction, log_c, stored_h = state
        norm = np.exp(u / alpha)
        x = 1 + correction / norm
        c = np.exp(log_c)
        h = np.exp(stored_h - 2 * time if exponential else stored_h)
        a = length * c + b * x
        zc, za = (h/c)**alpha, (h/a)**alpha
        za_to_c = (a/c)**alpha
        weight_a = za_to_c * psi(za_to_c)
        ac = length * weight_a + n - 1 - za * psi(za)
        bc = (length - 1) * (n - 1)/2 + (n - 1 - weight_a) + n - 1 - zc * psi(zc)
        damping = n/b * (a**(2-alpha) + length*c**(2-alpha))
        forcing = (a**(1-alpha)*ac - length*c**(1-alpha)*bc) / (b * beta)
        log_c_rate = n*c**(1-alpha) * correction/norm + bc/(beta*c**alpha)
        entropy_h = (psi(za)/a**alpha + length*psi(zc)/c**alpha)/beta
        log_h_rate = -2*h + entropy_h if exponential else -n*h**(1-alpha)*(1+h) + entropy_h
        return np.array([correction/alpha + (1+time)*(-damping*correction + norm*forcing),
                         (1+time)*log_c_rate, (1+time)*log_h_rate])

    def jac(u, state):
        steps = np.maximum(1, abs(state)) * 2e-6
        return np.column_stack([(field(u, state+s)-field(u, state-s))/(2*steps[i])
                                for i,s in enumerate(np.diag(steps))])

    u = np.log1p(times)
    result = solve_ivp(field, (0, u[-1]), [-0.6, np.log(0.6), np.log(0.7)], t_eval=u,
                       method="Radau", jac=jac, rtol=1e-9, atol=2e-12, max_step=0.12)
    assert result.success and len(result.t) == len(times)
    x = 1 + result.y[0] * np.exp(-u / alpha)
    log_h = result.y[2] - 2*times if exponential else result.y[2]
    return x, np.exp(result.y[1]), log_h, result.y[2]


def check(d, n, beta):
    b = d - 1
    length = b - 1
    alpha = 2 / n
    times = np.array([1.0, 1e4, 1e6])
    x, c, log_h, stored_h = log_solution(b, n, beta, times)
    initial = product(0.4, 0.6, 0.7, b)
    dense = solve_ivp(lambda t, flat: dense_drift(flat.reshape(d, d), n, beta).ravel(),
                      (0, times[0]), initial.ravel(), method="DOP853", rtol=1e-11, atol=1e-13)
    assert dense.success
    early = product(x[0], c[0], np.exp(log_h[0]), b)
    error = np.linalg.norm(dense.y[:, -1].reshape(d, d) - early)
    assert error < 1e-8

    rate_c = alpha * (n-1)*d*(d-1) / (2*beta*(length**alpha + length))
    late_c = np.diff(c[-2:]**alpha)[0] / np.diff(times[-2:])[0]
    assert abs(late_c/rate_c - 1) < 0.002
    drift = (length**(-alpha) + length)/(beta*rate_c)
    if n == 2:
        statistic = (stored_h[-1]-stored_h[-2])/np.log(times[-1]/times[-2])
        target = drift
        label = "centered logarithmic slope"
    else:
        p = 1-alpha
        statistic = np.exp(-p*log_h[-1])/times[-1]
        target = p*n/(1+p*drift)
        label = "h^(-p)/t"
    assert abs(statistic/target - 1) < 0.002
    loss = b*(x[-1]-1)**2/2 + (1+np.exp(log_h[-1]))**2/2
    assert abs(loss - 0.5) < 0.001
    print(f"d={d}, N={n}, beta={beta:g}, dense error={error:.2g}, loss={loss:.7f}, "
          f"{label}={statistic:.7f} (target {target:.7f})")


if __name__ == "__main__":
    for case in [(3, 3, 1.2), (4, 2, 1.0), (4, 3, 0.9), (5, 4, 1.3), (6, 5, 1.5)]:
        check(*case)
