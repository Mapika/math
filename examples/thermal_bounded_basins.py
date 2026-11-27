"""Replay depth-two polar dynamics, the bounded basins, and their transition.

Run with uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_bounded_basins.py
"""

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import polar
from scipy.optimize import brentq


def entropy_rates(s, beta):
    sums = s[:, None] + s[None, :]
    np.fill_diagonal(sums, np.inf)
    return np.sum(1 / sums, axis=1) / (2 * beta)


def product_velocity(w, beta):
    left, s, right = np.linalg.svd(w)
    residual = np.diag(np.diag(w) - 1)
    data = (s[:, None] + s[None, :]) * (left.T @ residual @ right.T)
    return left @ (np.diag(2 * s * entropy_rates(s, beta)) - data) @ right


def integrate(field, initial, times, tolerances=(1e-10, 1e-12)):
    shape = initial.shape
    sol = solve_ivp(lambda t, flat: field(flat.reshape(shape)).ravel(),
                    (0, times[-1]), initial.ravel(), t_eval=times,
                    rtol=tolerances[0], atol=tolerances[1], method='Radau')
    assert sol.success, sol.message
    return sol.y.T.reshape((-1, *shape))


def check_polar():
    rng = np.random.default_rng(27011)
    worst = 0.
    for width in (3, 4, 5, 7):
        for i in range(15):
            u = np.linalg.qr(rng.normal(size=(width, width)))[0]
            v = np.linalg.qr(rng.normal(size=(width, width)))[0]
            s = np.exp(rng.uniform(-1, 1, width))
            if i % 3 == 0:
                s[:2] = s[0]
            w = (u * s) @ v.T
            if i % 2:
                w[0] *= -1
            signs = rng.choice([-1, 1], size=width)
            x = signs[:, None] * w
            q = polar(x)[0]
            g = np.diag(np.diag(x) - signs)
            dx = signs[:, None] * product_velocity(w, 1.3)
            step = 1e-5 / max(np.linalg.norm(dx), 1.)
            slope = (polar(x + step * dx)[0] - polar(x - step * dx)[0]) / (2 * step)
            worst = max(worst, np.linalg.norm(slope - (q @ g @ q - g)))
    assert worst < 2e-7, worst
    print(f'60 signed polar derivatives at four widths, maximum error {worst:.3g}')


def check_boundary(width):
    m = width - 1
    beta_star = m*m / (3*m + 1)
    for multiple in (0.7, 1., 1.5):
        beta = multiple * beta_star
        c = 1 / (2 * beta)
        a_face = (1 + np.sqrt(1 + 2 * c * (m+1))) / 2

        def log_field(logs):
            a, h = np.exp(logs)
            return 2 * np.array([1 - a + c*((m-1)/(2*a) + 1/(a+h)),
                                 -1 - h + c*m/(a+h)])

        def active_root(h):
            return brentq(lambda a: a-1-c*((m-1)/(2*a)+1/(a+h)), 1, a_face+1)

        def normal(h):
            return 1 + h - c*m/(h+active_root(h))

        if multiple < 1:
            h_star = brentq(normal, 0, 10 * (1+c*m))
            target = [active_root(h_star), h_star]
        else:
            target = [a_face, 0.]
        end = 4000 if multiple == 1. else 160
        logs = integrate(log_field, np.log([1.7, 0.6]), [1, end])[-1]
        error = np.max(np.abs(np.exp(logs) - target))
        assert error < (3e-4 if multiple == 1. else 2e-8), (width, beta, error)
        print(f'd={width}, beta/beta*={multiple:g}, limiting entry error {error:.3g}')


def check_mixed_initial():
    width = 4
    signs = np.array([1, -1, 1, -1])
    h = np.array([[1.5,.2,.1,-.15],[.2,1.3,-.1,.03],
                  [.1,-.1,.9,.07],[-.15,.03,.07,1.1]])
    beta = .8

    def slice_velocity(x):
        s, v = np.linalg.eigh(x)
        assert min(s) > 0
        g = np.diag(np.diag(x) - signs)
        return -x @ g - g @ x + (v*(2*s*entropy_rates(s,beta))) @ v.T

    w = signs[:, None]*h
    early = integrate(lambda x: product_velocity(x,beta), w, [1])[0]
    samples = integrate(slice_velocity, h, [1,120])
    assert np.linalg.norm(signs[:,None]*early-samples[0]) < 2e-8
    late = samples[-1]
    residual = np.linalg.norm(product_velocity(signs[:,None]*late,beta))
    off = np.linalg.norm(late - np.diag(np.diag(late)))
    assert max(residual, off) < 3e-6, (residual,off)
    print(f'd={width}, nondiagonal signed positive definite start, endpoint residual {residual:.3g}')

    perturbed = w.copy()
    perturbed[0, 1] += .2
    times = [2,10,40]
    escaping = integrate(lambda x: product_velocity(x,beta), perturbed, times, (3e-9,1e-11))
    norms = [np.linalg.norm(x) for x in escaping]
    assert norms[2] > 3*norms[1] and norms[1] > 2*norms[0], norms
    print('same matrix with one perturbed entry, norms at 2, 10, 40:',
          ', '.join(f'{n:.3f}' for n in norms))


if __name__ == '__main__':
    check_polar()
    for d in (3, 4, 6):
        check_boundary(d)
    check_mixed_initial()
