"""Integrate the full depth-two equation and compare with the convex direction.

Run with uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_generic_spectrum.py
"""
from itertools import product

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import polar
from scipy.optimize import linprog
from scipy.special import logsumexp

from thermal_bounded_basins import product_velocity


def signs_and_weights(q):
    d = len(q)
    parity = round(np.linalg.det(q))
    signs = np.array([e for e in product((-1, 1), repeat=d) if np.prod(e) == parity])
    weights = np.linalg.det(np.eye(d) + signs[:, :, None] * q) / 2**d
    assert min(weights) > -1e-12
    assert abs(sum(weights) - 1) < 1e-12
    assert np.allclose(weights @ signs, np.diag(q), atol=1e-12)
    positive = weights > 1e-13
    return signs[positive], weights[positive]


def predicted_polar(q0, z):
    c, s = np.diag(np.cosh(z)), np.diag(np.sinh(z))
    return np.linalg.solve((c - s @ q0).T, (c @ q0 - s).T).T


def balance(q0):
    signs, weights = signs_and_weights(q0)
    z = np.zeros(len(q0))
    for _ in range(60):
        logits = np.log(weights) - signs @ z
        tilted = np.exp(logits - logsumexp(logits))
        mean = tilted @ signs
        if np.linalg.norm(mean) < 1e-12:
            break
        centered = signs - mean
        covariance = centered.T @ (tilted[:, None] * centered)
        step = np.linalg.lstsq(covariance, mean, rcond=1e-12)[0]
        z += step / max(1., np.max(np.abs(signs @ step)))
    q = predicted_polar(q0, z)
    assert np.linalg.norm(np.diag(q)) < 1e-10
    assert np.linalg.norm(q.T @ q - np.eye(len(q))) < 1e-10
    return q


def full_flow(w0, beta, times, rtol=1e-8):
    d = len(w0)
    off = np.where(~np.eye(d, dtype=bool))
    diagonal = np.diag_indices(d)
    active_size = d*d

    # Evolve (1+t)*r, W_off/(1+t), and the integrated residual z in
    # logarithmic time. The field only uses the first two variables.
    def scaled_product(u, active):
        inverse_scale = np.exp(-u)
        w = np.diag(inverse_scale*(1 + inverse_scale*active[:d]))
        w[off] = active[d:]
        return w

    def active_field(u, active):
        w = scaled_product(u, active)
        residual = active[:d]  # (1+t)*(diag(W)-1)
        left, s, right = np.linalg.svd(w)
        left_root = (left*s) @ left.T
        right_root = (right.T*s) @ right
        pair_sums = s[:, None] + s[None, :]
        np.fill_diagonal(pair_sums, np.inf)
        entropy = (left*(s*np.sum(1/pair_sums, axis=1)/beta)) @ right
        velocity = entropy - left_root*residual[None, :] - residual[:, None]*right_root
        return np.r_[residual + np.exp(2*u)*velocity[diagonal], velocity[off]-active[d:]]

    def field(u, state):
        return np.r_[active_field(u, state[:active_size]), state[:d]]

    def jacobian(u, state):
        # No velocity depends on z. Differencing its zero columns would ask
        # adaptive step selection to resolve a derivative which is identically zero.
        jac = np.zeros((active_size+d, active_size+d))
        active = state[:active_size]
        for j, value in enumerate(active):
            step = 5e-6 * max(1.0, abs(value))
            probe = active.copy()
            probe[j] += step
            plus = active_field(u, probe)
            probe[j] -= 2*step
            minus = active_field(u, probe)
            jac[:active_size, j] = (plus-minus)/(2*step)
        jac[active_size:, :d] = np.eye(d)
        return jac

    initial = np.r_[np.diag(w0)-1, w0[off], np.zeros(d)]
    grid = np.log1p(times)
    sol = solve_ivp(field, (0, grid[-1]), initial, method="Radau", t_eval=grid,
                    rtol=rtol, atol=rtol/50, jac=jacobian)
    assert sol.success, sol.message
    samples = []
    for u, state in zip(grid, sol.y.T):
        scale = np.exp(u)
        w = scale*scaled_product(u, state[:active_size])
        samples.append((w, state[-d:], state[:d]/scale))
    return samples


def positive_factor(rng, d):
    a = rng.normal(size=(d,d))
    return np.eye(d) + a @ a.T / d


def check_run(label, q0, h0, beta):
    w0 = q0 @ h0
    d = len(q0)
    qstar = balance(q0)
    decades = np.arange(2, 27, 4)
    times = np.r_[0.2, 2.0, 10.0**decades]
    samples = full_flow(w0, beta, times)
    tight_samples = full_flow(w0, beta, times, rtol=5e-10)
    direct = solve_ivp(lambda _, flat: product_velocity(flat.reshape(d, d), beta).ravel(),
                       (0, times[1]), w0.ravel(), t_eval=times[:2], method="DOP853",
                       rtol=1e-10, atol=1e-12)
    assert direct.success
    dense_error = max(np.linalg.norm(samples[i][0] - direct.y[:, i].reshape(d, d))
                      for i in range(2))
    assert dense_error < 5e-8, dense_error

    speed = (d-1)/(2*beta)
    signs, weights = signs_and_weights(q0)
    direction_errors = []
    speed_errors = []
    scaled_residuals = []
    polar_error = 0.0
    tolerance_error = 0.0
    for t, (w, z, r), (w_tight, z_tight, r_tight) in zip(times, samples, tight_samples):
        tilted = np.log(weights) - signs@z
        numerical_q = polar(w)[0]
        reconstructed = predicted_polar(q0, z)
        polar_error = max(polar_error, np.linalg.norm(numerical_q-reconstructed))
        predicted_diagonal = np.exp(tilted-logsumexp(tilted)) @ signs
        assert np.linalg.norm(predicted_diagonal-np.diag(numerical_q)) < 2e-6

        # Compare both tolerances in the evolved coordinates, where (1+t)*r
        # retains information beyond the precision of subtracting one from W_ii.
        tolerance_error = max(tolerance_error, np.linalg.norm((w-w_tight)/(1+t)),
                              np.linalg.norm(z-z_tight), (1+t)*np.linalg.norm(r-r_tight))
        if t >= 100:
            direction_errors.append(np.linalg.norm(w/t-speed*qstar)/(speed*np.sqrt(d)))
            speed_errors.append(np.max(abs(np.linalg.svd(w, compute_uv=False)/(t*speed)-1)))
            scaled_residuals.append(t*np.linalg.norm(r))

    assert polar_error < 2e-6, polar_error
    assert tolerance_error < 2e-6, tolerance_error
    assert np.all(np.diff(direction_errors) < 0), direction_errors
    assert direction_errors[-1] < 0.031 and speed_errors[-1] < 0.009
    assert scaled_residuals[-1] < 0.002, scaled_residuals
    trend = " ".join(f"{e:.3g}" for e in direction_errors)
    print(f"{label}, d={d}, det={np.linalg.det(q0):+.0f}, T=1e26, relative direction/speed "
          f"errors {direction_errors[-1]:.4g}/{speed_errors[-1]:.4g}, "
          f"T*||r||={scaled_residuals[-1]:.2g}, dense discrepancy={dense_error:.2g}, "
          f"polar transport discrepancy={polar_error:.2g}, "
          f"tolerance discrepancy={tolerance_error:.2g}\n"
          f"  direction errors at log10(t)=2,6,10,14,18,22,26: {trend}")
    return qstar


def check_support():
    q = 2*np.ones((3,3))/3 - np.eye(3)
    signs, weights = signs_and_weights(q)
    assert len(weights)==3 and np.all(signs.sum(axis=1)==-1)
    lp = linprog(np.zeros(len(weights)), A_eq=np.vstack([signs.T,np.ones(len(weights))]),
                 b_eq=[0,0,0,1],bounds=(0,None))
    assert lp.status==2
    print('Three mixed rows with a sign-support triangle excluding zero.')


if __name__ == '__main__':
    rng=np.random.default_rng(27063)
    for d, determinant in [(3,1),(3,-1),(4,1),(5,-1)]:
        q = np.linalg.qr(rng.normal(size=(d,d)))[0]
        if np.linalg.det(q)*determinant<0:
            q[0]*=-1
        h=positive_factor(rng,d)
        result = check_run('generic',q,h,1.2)
        if d==3:
            assert np.max(np.abs(np.abs(result)-np.rint(np.abs(result)))) < 1e-10
        if (d,determinant)==(3,1):
            result2=check_run('same polar',q,positive_factor(rng,d),1.2)
            assert np.allclose(result,result2)
    angle=np.array([.8,1.1])
    q=np.zeros((4,4))
    for i,a in enumerate(angle):
        q[2*i:2*i+2,2*i:2*i+2]=[[np.cos(a),-np.sin(a)],[np.sin(a),np.cos(a)]]
    assert len(signs_and_weights(q)[0])==4
    check_run('restricted support',q,positive_factor(rng,4),1.2)
    check_support()
