"""Check the conditional law of the depth-dependent singular-value coefficient."""

from math import atanh, exp, expm1, gamma, log1p, pi, sin

import numpy as np
from scipy.integrate import quad


def scaled_survival(depth, sign, threshold):
    """Integrate the chi-four survival function against the angular law."""
    p = 1 - 2 / depth
    scale = threshold**p if sign == 1 else 1

    def integrand(angle_scaled):
        # D=sin(angle) has CDF 1-cos(angle). Scaling resolves its upper-tail layer.
        angle = angle_scaled / scale
        d = sin(angle)
        if d >= 1:
            return 0.0
        common = exp(-p * log1p(d) / 2)
        difference = common * expm1(p * atanh(d))
        bracket = difference if sign == 1 else difference + 2 * common
        w = (threshold**p * bracket)**(2 / p)
        return scale * sin(angle) * (1 + w) * exp(-w)

    upper = scale * pi / 2
    points = [v / p for v in (1, 3, 8) if v / p < upper]
    return quad(integrand, 0, upper, points=points, epsabs=2e-10, epsrel=2e-10)[0]


def main():
    rng = np.random.default_rng(270311)
    matrices = rng.normal(size=(150000, 2, 2))
    a, b = np.linalg.svd(matrices, compute_uv=False).T
    signs = np.sign(np.linalg.det(matrices))
    for depth in (3, 4, 5):
        p = 1 - 2 / depth
        for sign in (-1, 1):
            select = signs == sign
            coefficient = (b[select]**(-p) - sign * a[select]**(-p))**(-1 / p)
            # Use different thresholds so both components have substantial tail mass.
            xs = (0.04, 0.09, 0.18) if sign == -1 else (1, 3, 10)
            discrepancies = []
            for x in xs:
                predicted = scaled_survival(depth, sign, x)
                if sign == 1:
                    predicted /= x**(2 * p)
                discrepancies.append(abs((coefficient > x).mean() - predicted))
            assert max(discrepancies) < 0.008, discrepancies
            print(f'Depth {depth}, determinant {sign:+d}, maximum survival error '
                  f'{max(discrepancies):.5f}')
        constant = gamma(2 + p) / (2 * p**2)
        ratios = [scaled_survival(depth, 1, x) / constant for x in (1e4, 1e8)]
        assert abs(ratios[-1] - 1) < 1e-4, ratios
        print(f'Depth {depth}, scaled positive tail / predicted constant: '
              f'{ratios[0]:.8f}, {ratios[1]:.8f}')


if __name__ == '__main__':
    main()
