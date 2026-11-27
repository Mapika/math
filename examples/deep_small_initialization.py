"""Compare dense balanced layer gradient flow with the predicted small-scale limits.

Run with uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/deep_small_initialization.py.
Each row gives endpoint error against the selected branch and relative error in the
singular-value coefficient, at the three scales in decreasing order.
"""

import numpy as np
from scipy.integrate import solve_ivp


def product(layers):
    value = np.eye(2)
    for layer in layers:
        value = layer @ value
    return value


def dense_endpoint(g, depth, scale):
    u, s, vt = np.linalg.svd(scale * g)
    h = np.diag(s ** (1 / depth))
    layers = np.repeat(h[np.newaxis, :, :], depth, axis=0)
    layers[0] = h @ vt
    layers[-1] = u @ h

    def gradient(time, flat):
        layers = flat.reshape(depth, 2, 2)
        prefix = [np.eye(2)]
        for layer in layers:
            prefix.append(layer @ prefix[-1])
        residual = np.diag(1 - np.diag(prefix[-1]))
        suffix = np.eye(2)
        grads = np.empty_like(layers)
        for j in reversed(range(depth)):
            grads[j] = suffix.T @ residual @ prefix[j].T
            suffix = suffix @ layers[j]
        return grads.ravel()

    def close_to_target(time, flat):
        w = product(flat.reshape(depth, 2, 2))
        return np.linalg.norm(1 - np.diag(w)) - 3e-10

    close_to_target.terminal = True
    close_to_target.direction = -1
    result = solve_ivp(
        gradient, (0, 2e4 * scale ** (2 / depth - 1)), layers.ravel(),
        method="DOP853", events=close_to_target, rtol=2e-12, atol=1e-14,
    )
    assert result.status == 1, result.message
    return product(result.y[:, -1].reshape(depth, 2, 2))


def main():
    starts = [
        [[1.2, 0.6], [0.2, 0.85]],
        [[-0.75, -0.8], [0.25, -1.2]],
        [[-0.6, -0.9], [-0.5, 0.85]],
        [[-1.3, 0.6], [0.2, 0.1]],
    ]
    for depth in (3, 5):
        p = 1 - 2 / depth
        for g in map(np.array, starts):
            a, b = np.linalg.svd(g, compute_uv=False)
            d = np.sign(np.linalg.det(g))
            e = np.sign(g[0, 1] + g[1, 0])
            coefficient = (b ** (-p) - d * a ** (-p)) ** (-1 / p)
            branch = np.array([[1, e], [e, 1]])
            errors, ratios = [], []
            for scale in (1e-3, 1e-5, 1e-7):
                w = dense_endpoint(g, depth, scale)
                assert np.sign(np.linalg.det(w)) == d
                errors.append(np.max(np.abs(w - branch)))
                small = np.linalg.svd(w, compute_uv=False)[-1]
                ratios.append(abs(small / (scale * coefficient) - 1))
            print(f"N={depth} det={d:+.0f} branch={e:+.0f} "
                  f"entry errors {np.round(errors, 7)}  coefficient errors {np.round(ratios, 7)}")
            assert errors[-1] < errors[0] and ratios[-1] < ratios[0]


if __name__ == "__main__":
    main()
