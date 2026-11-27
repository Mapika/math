"""Long-time replay of the full width-two, fixed-temperature matrix equation.

Run with uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_fixed_deep.py

Times are physical. Residuals are stored separately from the unit observed
targets, with two different rescalings. An analytic two-by-two singular frame
retains rotation components smaller than machine epsilon relative to one.
"""

import numpy as np
from scipy.integrate import solve_ivp

from thermal_scaled_rotations import matrix_velocity
from thermal_regular_flow import physical


def dominant_axis(diff, twice_off):
    """Unit leading eigenvector of a symmetric 2x2 matrix from its two contrasts."""
    gap = np.hypot(diff, twice_off)
    tangent = twice_off / (abs(diff) + gap)
    direction = np.array([1.0, tangent]) if diff >= 0 else np.array([tangent, 1.0])
    return direction / np.hypot(1, tangent)


def singular_frame(w):
    a, b = w[0]
    c, d = w[1]
    frobenius_sq = a*a + b*b + c*c + d*d
    diff_l, off_l = a*a + b*b - c*c - d*d, 2 * (a*c + b*d)
    diff_r, off_r = a*a + c*c - b*b - d*d, 2 * (a*b + c*d)
    gap = np.hypot(diff_l, off_l)
    if gap < 1e-9 * frobenius_sq:
        return np.linalg.svd(w)
    u = dominant_axis(diff_l, off_l)
    v = dominant_axis(diff_r, off_r)
    if u @ w @ v < 0:
        v = -v
    det = a * d - b * c
    large = np.sqrt((frobenius_sq + gap) / 2)
    e = np.sign(det)
    left = np.array([[u[0], -u[1]], [u[1], u[0]]])
    right_t = np.array([[v[0], v[1]], [-e * v[1], e * v[0]]])
    return left, np.array([large, abs(det) / large]), right_t


def velocity(w, residual, depth, beta):
    left, s, right_t = singular_frame(w)
    q = 2 - 2 / depth
    powers = np.arange(depth)
    weights = (s[1] / s[0]) ** (2 * powers / depth)
    mean = weights @ powers / weights.sum()
    mobility = np.full((2, 2), s[0]**q * weights.sum())
    np.fill_diagonal(mobility, depth * s**q)
    spectral_entropy = s**(q - 1) * [depth - 1 - mean, mean]
    force = np.diag(spectral_entropy / beta) - mobility * (left.T @ np.diag(residual) @ right_t.T)
    return left @ force @ right_t


def decode(u, state, residual_power):
    residual = state[:2] * np.exp(-u * residual_power)
    w = np.diag(1 + residual)
    w[0, 1], w[1, 0] = np.sinh(state[2:])
    return w, residual


def replay(g, depth, beta, times, residual_power, tolerance):
    def rhs(u, state):
        w, residual = decode(u, state, residual_power)
        drift = velocity(w, residual, depth, beta)
        # u = log(1+t). The four changes of dependent variables are invertible.
        observed = residual_power * state[:2] + np.exp(u * (1 + residual_power)) * drift.diagonal()
        missing = np.exp(u) * drift[[0, 1], [1, 0]] / np.cosh(state[2:])
        return np.concatenate([observed, missing])

    initial = np.r_[g.diagonal() - 1, np.arcsinh(g[[0, 1], [1, 0]])]
    solution = solve_ivp(rhs, (0, np.log1p(times[-1])), initial,
                         t_eval=np.log1p(times), method="Radau",
                         rtol=tolerance, atol=tolerance * 0.01)
    assert solution.success and len(solution.t) == len(times)
    return [decode(u, state, residual_power) for u, state in zip(solution.t, solution.y.T)]


def diagnostics(samples, depth, times):
    w, residual = samples[-1]
    s, h = singular_frame(w)[1]
    previous_h = singular_frame(samples[-2][0])[1][1]
    exponent = np.log(h / previous_h) / np.log(times[-1] / times[-2])
    return np.r_[s**(2/depth) / times[-1], np.log(h) / np.log(times[-1]), exponent,
                 s**2 * residual, w[[0, 1], [1, 0]] / s]


def check_fields():
    rng = np.random.default_rng(20072)
    for depth in (3, 4, 5):
        for g in [np.eye(2), np.array([[0.6, -0.8], [0.8, 0.6]]), *rng.normal(size=(30, 2, 2))]:
            dense = matrix_velocity(g.ravel(), depth, 1.2).reshape(2, 2)
            assert np.allclose(velocity(g, g.diagonal() - 1, depth, 1.2), dense,
                               rtol=1e-11, atol=5e-12)


def check_ray(g, depth, beta):
    times = np.array([2.0, 1e6, 1e8, 1e10])
    samples = replay(g, depth, beta, times, depth, 1e-8)
    repeat = replay(g, depth, beta, times, depth - 0.25, 3e-9)
    dense = physical(g, depth, beta, 0, times[0]).y[:, -1].reshape(2, 2)
    assert np.allclose(samples[0][0], dense, rtol=4e-8, atol=4e-8)
    metrics = diagnostics(samples, depth, times)
    difference = np.max(abs(metrics - diagnostics(repeat, depth, times)))
    assert difference < 2e-6
    s_rate, raw_exponent, slope, first, second, ab, ba = metrics
    assert abs(s_rate - 2 * (1 - 1/depth) / beta) < 0.002
    assert abs(slope - depth / (2 * (depth - 1))) < 0.002
    assert max(abs(first - (depth-1)/beta), abs(second - (depth-1)/beta)) < 0.006
    index = np.argmax(abs(g[[0, 1], [1, 0]]))
    winning_sign = np.sign(g[[0, 1], [1, 0]][index])
    assert abs([ab, ba][index] - winning_sign) < 1e-5 and abs([ba, ab][index]) < 1e-5
    print(f"N={depth}, sign(det)={np.sign(np.linalg.det(g)):+g}, beta={beta:g}, "
          f"s^(2/N)/T={s_rate:.7f}, log(h)/log(T)={raw_exponent:.6f}, "
          f"window slope={slope:.7f}, s²*residual=({first:.7f}, {second:.7f}), "
          f"off-diagonals/s=({ab:.3g}, {ba:.3g}), repeat diff={difference:.2g}")


if __name__ == "__main__":
    check_fields()
    for n in (3, 4, 5):
        check_ray(np.array([[0.8, 0.7], [-0.2, 1.1]]), n, 1.0)
        check_ray(np.array([[0.4, 0.45], [-1.1, -1.8]]), n, 1.25)
