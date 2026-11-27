"""Check the physical flow on transitive matrix algebras, including a nonabelian example.

Run with uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_deep_profiles.py
"""

from itertools import permutations

import numpy as np
from scipy.integrate import solve_ivp

from thermal_wide_blocks import dense_drift


def group_table(d):
    """Entries index the group elements g^{-1}h (first row in group order)."""
    if d != 6:
        return (np.arange(d)[None, :] - np.arange(d)[:, None]) % d
    group = list(permutations(range(3)))
    table = np.zeros((d, d), dtype=int)
    for i, g in enumerate(group):
        inv = np.argsort(g)
        for j, h in enumerate(group):
            table[i, j] = group.index(tuple(inv[list(h)]))
    return table


def thermal_parts(w, depth, beta):
    """Entropy drift Y and mobility of the identity on the rescaled full matrix."""
    u, s, vt = np.linalg.svd(w)
    alpha = 2/depth
    weights = np.zeros(len(s))
    mult = np.zeros((len(s), len(s)))
    for j in range(depth):
        pair = s[:, None]**(alpha*(depth-1-j)) * s[None, :]**(alpha*j)
        mult += pair
    for j in range(1, depth):
        contribution = j*s[:, None]**(alpha*j) * s[None, :]**(alpha*(depth-1-j))/mult
        np.fill_diagonal(contribution, 0.0)
        weights += contribution.sum(axis=1)
    entropy = (u * (s**(1-alpha)*weights / beta)) @ vt
    metric = u @ (mult * (u.T @ vt.T)) @ vt
    return s, entropy, metric


def integrate(initial, table, depth, beta, times, tolerance):
    alpha = 2/depth
    d = len(table)

    def shape(u, state):
        inverse = np.exp(-u/alpha)
        coefficients = np.r_[inverse*(1+state[0]*inverse), state[1:]]
        return coefficients[table]

    def field(u, state):
        _, entropy, metric = thermal_parts(shape(u, state), depth, beta)
        velocity = entropy - state[0]*metric
        return np.r_[state[0]/alpha + np.exp(2*u/alpha)*np.trace(velocity)/d,
                     velocity[0, 1:]-state[1:]/alpha]

    def jacobian(u, state):
        steps = np.maximum(1, abs(state))*5e-6
        return np.column_stack([(field(u, state+step)-field(u, state-step))/(2*steps[j])
                                for j, step in enumerate(np.diag(steps))])

    grid = np.log1p(times)
    start = np.r_[initial[0]-1, initial[1:]]
    sol = solve_ivp(field, (0, grid[-1]), start, method="Radau", t_eval=grid,
                    jac=jacobian, rtol=tolerance, atol=tolerance/40)
    assert sol.success, sol.message
    return [(shape(u, state), state[0]) for u, state in zip(grid, sol.y.T)]


def check(initial, depth, beta):
    d = len(initial)
    table = group_table(d)
    times = np.array([0.5, 1e3, 1e6])
    alpha = 2/depth
    samples = integrate(initial, table, depth, beta, times, 1e-8)
    tight = integrate(initial, table, depth, beta, times, 5e-10)
    tolerance_error = max(np.linalg.norm(w1-w2) + abs(y1-y2)
                          for (w1, y1), (w2, y2) in zip(samples, tight))
    start = initial[table]
    if d == 6:
        assert np.linalg.norm(start @ start.T-start.T @ start) > 0.1
    direct = solve_ivp(lambda t, flat: dense_drift(flat.reshape(d, d), depth, beta).ravel(),
                       (0, times[0]), start.ravel(), method="DOP853", rtol=3e-11, atol=3e-13)
    assert direct.success
    early = samples[0][0]*(1+times[0])**(1/alpha)
    dense_error = np.linalg.norm(early - direct.y[:, -1].reshape(d, d))
    assert dense_error < 2e-7 and tolerance_error < 2e-6, (dense_error, tolerance_error)

    sample, scaled_residual = samples[-1]
    s, entropy, metric = thermal_parts(sample, depth, beta)
    target = alpha*(depth-1)*d*(d-1)/(2*beta)
    radial_error = abs(np.sum(s**alpha)*(1+times[-1])/times[-1]/target-1)
    instantaneous = np.trace(entropy)/np.trace(metric)
    defect = np.linalg.norm(sample/alpha-(entropy-metric*instantaneous))/np.linalg.norm(sample)
    r = scaled_residual/(1+times[-1])**(1/alpha)
    assert radial_error < 1e-4 and defect < 0.02
    assert abs(scaled_residual-instantaneous) < 1e-7
    ratios = ", ".join(f"{value:.4g}" for value in s/s[0])
    print(f"d={d}, N={depth}, dense discrepancy={dense_error:.2g}, tolerance difference={tolerance_error:.2g}, "
          f"relative radial error={radial_error:.2g}, observed residual={r:.2g}, "
          f"finite-time profile defect={defect:.3g}, singular ratios=[{ratios}]")


def check_rank_example(d, depth, beta, sign):
    """Use logarithmic singular magnitudes to resolve the subleading mode."""
    alpha = 2/depth
    m = d-1
    mu0 = d*(depth-1)/2
    powers = np.arange(depth)
    h0, y0 = 0.18, 6.0
    times = np.array([0.05, 1e14, 1e18])

    def decode(state):
        residual_y, log_y, log_h = state
        y, h = np.exp(log_y), np.exp(log_h)
        g = residual_y/y
        x = (d*(1+g) - sign*h)/m
        return g, x, y, h

    def field(u, state):
        g, x, y, h = decode(state)
        s = np.hypot(x, y)
        z = (h/s)**alpha
        weights = z**powers
        mu = weights@powers/np.sum(weights)
        ms, mh = mu0-mu, m*mu
        log_y_rate = ms/(beta*s**alpha)
        log_h_rate = -depth*sign*h**(1-alpha)*g + mh/(beta*h**alpha)
        damping = depth*(m*s**(2-alpha) + h**(2-alpha))/d
        drive = (m*x*log_y_rate + sign*h**(1-alpha)*mh/beta)/d
        return np.exp(u)*np.array([-(damping-log_y_rate)*state[0]+y*drive,
                                   log_y_rate, log_h_rate])

    def jacobian(u, state):
        steps = 4e-6*np.maximum(1, abs(state))
        return np.column_stack([(field(u, state+s)-field(u, state-s))/(2*steps[j])
                                for j, s in enumerate(np.diag(steps))])

    start = np.array([0., np.log(y0), np.log(h0)])
    grid = np.log1p(times)
    sol = solve_ivp(field, (0, grid[-1]), start, t_eval=grid, method="Radau",
                    jac=jacobian, rtol=1e-9, atol=1e-12)
    assert sol.success

    def reconstruct(state):
        _, x, y, h = decode(state)
        spectrum = [sign*h] + [x+1j*y]*(m//2) + [x-1j*y]*(m//2)
        row = np.fft.ifft(spectrum).real
        return row[group_table(d)]

    w0 = reconstruct(start)
    direct = solve_ivp(lambda t, flat: dense_drift(flat.reshape(d, d), depth, beta).ravel(),
                       (0, times[0]), w0.ravel(), method="DOP853", rtol=2e-11, atol=2e-13)
    assert direct.success
    discrepancy = np.linalg.norm(reconstruct(sol.y[:, 0])-direct.y[:, -1].reshape(d, d))
    exponent = (sol.y[2, -1]-sol.y[2, -2])/np.log(times[-1]/times[-2])
    target = depth*(d-1)/(d*(depth-1))
    g, x, y, h = decode(sol.y[:, -1])
    speed_error = abs(y**alpha/times[-1]/(alpha*mu0/beta)-1)
    assert discrepancy < 1e-7 and speed_error < 1e-4 and abs(exponent-target) < 1e-3
    print(f"rank-{m} limit, d={d}, N={depth}, sign={sign:+d}, dense discrepancy={discrepancy:.2g}, "
          f"small-mode exponent={exponent:.7f} (target {target:.7f}), "
          f"relative speed discrepancy={speed_error:.2g}, h/y={h/y:.2g}")


if __name__ == "__main__":
    check(np.array([0.6, 1.3, -0.4]), 3, 1.1)
    check(np.array([0.3, -0.8, 0.25, 1.4]), 4, 1.2)
    check(np.array([0.45, 0.9, -0.2, -0.55, 0.3, 1.05]), 3, 0.8)
    check_rank_example(3, 4, 1.0, 1)
    check_rank_example(5, 3, 1.3, -1)
