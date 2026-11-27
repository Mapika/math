"""Recover the limiting polar direction from a rational orthogonal input.

The exact face calculation enumerates sign patterns. The separate certificate
checker decides equal speeds in polynomially many rank tests.

From the repository root run
uv run --no-project --python 3.12 --with sympy==1.14.0 --with z3-solver==5.4.1.0 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_polar_endpoints.py
"""

from itertools import product

import numpy as np
import sympy as sp
import z3
from scipy.special import logsumexp

from thermal_generic_spectrum import full_flow, positive_factor


def sign_face(q):
    d = q.rows
    if d < 3 or q.cols != d or q.T * q != sp.eye(d):
        raise ValueError("expected a square orthogonal matrix of width at least three")
    if any(x.is_Rational is not True for x in q):
        raise ValueError("entries must be exact rational numbers")
    weights = {}
    for sign in product((-1, 1), repeat=d):
        weight = (sp.eye(d) + sp.diag(*sign) * q).det() / 2**d
        if weight > 0:
            weights[sign] = weight
    assert sum(weights.values()) == 1
    variables = [z3.Real(f"p_{i}") for i in range(len(weights))]
    solver = z3.Solver()
    solver.add([x >= 0 for x in variables])
    solver.add(sum(variables) == 1)
    for entries in zip(*weights):
        solver.add(sum(e * x for e, x in zip(entries, variables)) == 0)
    if solver.check() == z3.unsat:
        raise ValueError("zero is outside the supported-sign hull")
    face = []
    for sign, x in zip(weights, variables):
        solver.push()
        solver.add(x > 0)
        if solver.check() == z3.sat:
            face.append(sign)
        solver.pop()
    return weights, face


def centered_weights(weights, face):
    signs = np.array(face)
    # Directions orthogonal to the span act trivially on these weights.
    _, singular, right = np.linalg.svd(signs, full_matrices=False)
    coords = signs @ right[singular > 1e-10].T
    log_initial = np.log([float(weights[e]) for e in face])
    x = np.zeros(coords.shape[1])
    for _ in range(200):
        logits = log_initial - coords @ x
        probs = np.exp(logits - logsumexp(logits))
        mean = probs @ coords
        if np.linalg.norm(mean) < 1e-13:
            return dict(zip(face, probs))
        centered = coords - mean
        step = np.linalg.solve(centered.T @ (probs[:, None] * centered), mean)
        x += step / max(1.0, max(abs(coords @ step)))
    raise ArithmeticError("restricted centering did not converge")


def recover_chart(q, weights, b):
    d = q.rows
    signed = sp.diag(*b) * q
    initial = (sp.eye(d) - signed) * (sp.eye(d) + signed).inv()
    a = np.zeros((d, d))
    for i in range(d):
        for j in range(i + 1, d):
            flipped = tuple(-x if k in (i, j) else x for k, x in enumerate(b))
            a[i, j] = int(sp.sign(initial[i, j])) * np.sqrt(weights.get(flipped, 0) / weights[b])
            a[j, i] = -a[i, j]
    identity = np.eye(d)
    return np.diag(b) @ np.linalg.solve((identity + a).T, (identity - a).T).T


def endpoint(q):
    """Return a floating endpoint, given a rational orthogonal matrix."""
    q = sp.Matrix(q)
    weights, face = sign_face(q)
    centered = centered_weights(weights, face)
    return recover_chart(q, centered, face[0])


def test_charts(q):
    weights, face = sign_face(q)
    centered = centered_weights(weights, face)
    charts = [recover_chart(q, centered, b) for b in face]
    ref = charts[0]
    assert all(np.linalg.norm(ref - alt) < 1e-11 for alt in charts)
    assert np.linalg.norm(ref.T @ ref - np.eye(q.rows)) < 1e-11
    assert np.linalg.norm(np.diag(ref)) < 1e-11
    return ref, len(weights), len(face)


def check_flow(q, target, label, h, beta):
    w0 = np.array(q, dtype=float) @ h
    speed = (len(w0) - 1) / (2 * beta)
    times = 10.0**np.array([2., 8., 16., 26.])
    first = full_flow(w0, beta, times)
    second = full_flow(w0, beta, times, rtol=5e-10)
    error = []
    spectral = []
    for t, (w, z, r), (w2, z2, r2) in zip(times, first, second):
        assert max(np.linalg.norm((w-w2)/t), np.linalg.norm(z-z2), t*np.linalg.norm(r-r2)) < 3e-7
        error.append(np.linalg.norm(w/(t*speed) - target, ord=2))
        spectral.append(max(abs(np.linalg.svd(w/(t*speed), compute_uv=False) - 1)))
    assert all(x > y for x, y in zip(error, error[1:]))
    assert all(x > y for x, y in zip(spectral, spectral[1:]))
    assert spectral[-1] <= error[-1] < error[0]
    print(f"{label}, T=1e26: relative direction/speed errors {error[-1]:.5g}/{spectral[-1]:.5g}, "
          f"initial-checkpoint errors {error[0]:.5g}/{spectral[0]:.5g}")


if __name__ == "__main__":
    eye = sp.eye(4)
    skew = sp.Matrix(4, 4, lambda i, j: j-i)
    q = (eye-skew) * (eye+skew).inv()
    rt3 = np.sqrt(3)
    expected = np.array([[0, -rt3, 0, 1], [-rt3, 0, -1, 0],
                         [0, -1, 0, -rt3], [1, 0, -rt3, 0]]) / 2
    ref, total, facial = test_charts(q)
    assert (total, facial) == (7, 6) and np.linalg.norm(ref - expected) < 1e-12
    parity = sp.diag(-1, 1, 1, 1)
    flipped, _, _ = test_charts(parity*q)
    assert np.linalg.norm(flipped - np.array(parity, dtype=float) @ expected) < 1e-12
    cycle = sp.Matrix([[0, 1, 0], [0, 0, 1], [1, 0, 0]])
    assert sign_face(cycle) == sign_face(cycle.T)
    assert np.linalg.norm(endpoint(cycle) - endpoint(cycle.T)) > 1
    rotation = sp.Matrix([[sp.Rational(3, 5), -sp.Rational(4, 5)],
                          [sp.Rational(4, 5), sp.Rational(3, 5)]])
    large, nt, nf = test_charts(sp.diag(q, rotation))
    assert (nt, nf) == (14, 12) and np.linalg.norm(large[:4, :4] - expected) < 1e-11
    print("Exact sign faces and every surviving chart agree in widths 4 and 6; "
          "identical weight data with different orientation signs checked in width 3.")
    check_flow(q, expected, "rational proper face", np.eye(4), 1.)
    check_flow(parity*q, flipped, "opposite determinant", positive_factor(np.random.default_rng(67), 4), 1.7)
