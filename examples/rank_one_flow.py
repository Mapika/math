"""Compare the rank-one endpoint formula against dense balanced layer flow."""

import numpy as np


def rotation(angle):
    return np.array([[np.cos(angle), -np.sin(angle)], [np.sin(angle), np.cos(angle)]])


def balanced_layers(depth, s, u, v, rotate_hidden=True):
    directions = [v]
    for i in range(depth - 1):
        direction = rotation(0.37 + 0.9 * i)[:, 0] if rotate_hidden else np.array([1.0, 0.0])
        directions.append(direction)
    directions.append(u)
    return s ** (1 / depth) * np.array(
        [np.outer(b, a) for a, b in zip(directions, directions[1:])]
    )


def layer_gradients(layers):
    # layers are ordered from input to output. All derivatives use full matrices.
    depth, batch = layers.shape[:2]
    identity = np.broadcast_to(np.eye(2), (batch, 2, 2))
    prefixes = [identity]
    for layer in layers:
        prefixes.append(layer @ prefixes[-1])
    residual = np.zeros_like(prefixes[-1])
    residual[:, 0, 0] = 1 - prefixes[-1][:, 0, 0]
    residual[:, 1, 1] = 1 - prefixes[-1][:, 1, 1]
    gradient = np.empty_like(layers)
    suffix = identity
    for k in reversed(range(depth)):
        gradient[k] = suffix.swapaxes(-1, -2) @ residual @ prefixes[k].swapaxes(-1, -2)
        suffix = suffix @ layers[k]
    return gradient


def endpoint(depth, s, u, v):
    sums = u + v
    if np.any(sums == 0):
        return np.diag((sums != 0).astype(float))
    c = s ** (2 / depth) * (u[0] ** 2 - v[0] ** 2)
    low, high = 0.0, np.sqrt(abs(c) + 3.0)
    for _ in range(70):
        mid = (low + high) / 2
        if mid**4 < c**2 + 4 * mid ** (4 - 2 * depth):
            low = mid
        else:
            high = mid
    h = (low + high) / 2
    factor = np.sign(sums.prod()) * h ** (depth - 2) / 2
    return np.array([[1, factor * (h * h + c)], [factor * (h * h - c), 1]])


def main():
    # Exact boundary inputs use coordinate-aligned hidden factors.
    a = np.array([0.6, 0.8])
    b = np.array([0.8, -0.6])
    e = np.array([1.0, 0.0])
    cases = [
        (0.71, a, b, True), (0.13, a, -b, True),
        (0.45, -a, -b, True), (1.4, b, a, True),
        (5.0, a, a, False), (1.2, a, np.array([-0.6, 0.8]), False),
        (0.8, a, np.array([0.6, -0.8]), False), (0.7, e, e, False),
        (0.85, a, -a, False),
    ]
    for depth in (2, 3, 5):
        layers = np.stack([balanced_layers(depth, *args) for args in cases], axis=1)
        expected = np.stack([endpoint(depth, *args[:3]) for args in cases])
        step = 0.01
        for _ in range(6000):
            k1 = layer_gradients(layers)
            k2 = layer_gradients(layers + step * k1 / 2)
            k3 = layer_gradients(layers + step * k2 / 2)
            k4 = layer_gradients(layers + step * k3)
            layers += step * (k1 + 2 * k2 + 2 * k3 + k4) / 6
        product = layers[0]
        for layer in layers[1:]:
            product = layer @ product
        endpoint_error = np.abs(product[:-1] - expected[:-1]).max()
        zero_norm = np.linalg.norm(product[-1])
        assert endpoint_error < 2e-7, (depth, endpoint_error)
        assert zero_norm < 2e-4, (depth, zero_norm)
        print(f"Depth {depth}: maximum fitted-endpoint error {endpoint_error:.2e}, "
              f"all-negative start remaining norm {zero_norm:.2e}")


if __name__ == "__main__":
    main()
