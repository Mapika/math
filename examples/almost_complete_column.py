"""Check the reciprocal-slope formulation and the binary border-cycle family.

Run from the repository root with
uv run --no-project --python 3.12 --with sympy==1.14.0 --with z3-solver==5.4.1.0 python examples/almost_complete_column.py
"""

from itertools import combinations, product
from random import Random

from sympy import Poly, QQ, symbols
from z3 import And, Or, Real, SolverFor, sat, unsat


def determinant(matrix, rows, cols):
    (a, b, c), (d, e, f), (g, h, i) = [[matrix[r][j] for j in cols] for r in rows]
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def direct(data):
    height, width = len(data), len(data[0])
    matrix = [[Real(f'm_{i}_{j}') if value is None else value for j, value in enumerate(row)]
              for i, row in enumerate(data)]
    solver = SolverFor('QF_NRA')
    for row in matrix:
        solver.add(*[entry >= 0 for entry in row])
    for rows, cols in product(combinations(range(height), 3), combinations(range(width), 3)):
        solver.add(determinant(matrix, rows, cols) == 0)
    result = solver.check()
    assert result in (sat, unsat)
    return result


def inverse_slopes(data):
    height, width = len(data), len(data[0])
    anchor = [Real(f'a_{i}') if row[0] is None else row[0] for i, row in enumerate(data)]
    b = [Real(f'b_{i}') for i in range(height)]
    solver = SolverFor('QF_NRA' if any(row[0] is None for row in data) else 'QF_LRA')
    solver.add(*[value >= 0 for value in anchor])
    for j in range(1, width):
        w, ell, t = [Real(f'{name}_{j}') for name in ('w', 'ell', 't')]
        proportional = [w >= 0]
        line = []
        offsets = []
        for i in range(height):
            offset = b[i] - ell * anchor[i]
            offsets.append(offset)
            if data[i][j] is not None:
                proportional.append(w * anchor[i] == data[i][j])
                line.append(offset == t * data[i][j])
        positive = And(t >= 1, *line, *[off >= 0 for off in offsets])
        negative = And(t <= -1, *line, *[off <= 0 for off in offsets])
        solver.add(Or(And(*proportional), positive, negative))
    result = solver.check()
    assert result in (sat, unsat)
    return result


def check_formulations():
    rng = Random(271126)
    cases = [
        [[0, 1, 1], [1, 0, 1], [1, 1, 0]],
        [[0, 1, 2, 0], [1, 2, 4, 3], [2, 4, 8, 6]],
        [[None, 1, 2], [1, 1, 1], [1, 2, 2]],
    ]
    for _ in range(72):
        data = [[rng.randrange(4) for _ in range(4)] for _ in range(3)]
        data[1][0] = 1
        for i, j in product(range(3), range(1, 4)):
            if rng.randrange(4) == 0:
                data[i][j] = None
        if rng.randrange(2):
            data[0][0] = None
        cases.append(data)
    counts = {str(sat): 0, str(unsat): 0}
    for data in cases:
        expected = direct(data)
        assert inverse_slopes(data) == expected, data
        counts[str(expected)] += 1
    assert all(counts.values())
    print(f'Ordinary minors and the reciprocal-slope model agree on {len(cases)} cases: {counts}.')


def binary_cycles():
    z, x = symbols('z x')
    for n in (4, 6, 8, 12, 20):
        d = n - 1
        modulus = Poly(z**d - 2 * sum(z**j for j in range(d)), z, domain=QQ)
        assert modulus.is_irreducible and modulus.eval(2) < 0 < modulus.eval(3)

        # Work exactly in Q[z]/(the Eisenstein polynomial).
        one = Poly(1, z, domain=QQ)
        generator = Poly(z, z, domain=QQ)
        reciprocal = generator.invert(modulus)
        inv_difference = (generator - one).invert(modulus)
        shift = ((generator - 2) * inv_difference).rem(modulus)
        corner = shift.invert(modulus)
        assert (corner * shift).rem(modulus) == one
        rows = [(reciprocal**i).rem(modulus) for i in range(n)]
        columns = [(inv_difference * generator**j).rem(modulus) for j in range(n)]
        observed = set()
        for i, row_factor in enumerate(rows):
            margin = 2 if i == n - 1 else 1
            for j, target in ((i, margin), ((i + 1) % n, 1 if i == n - 1 else 2)):
                fitted = ((shift + row_factor * columns[j]) * margin).rem(modulus)
                assert fitted == Poly(target, z, domain=QQ)
                observed.add(target)
        assert observed == {1, 2}
        elimination = Poly((1-x)**n - (2-x)**(n-1)*(QQ(1,2)-x), x, domain=QQ)
        assert elimination.degree() == d and elimination.is_irreducible
        assert elimination.count_roots(0, QQ(1,2)) == 1
        assert elimination.count_roots() == 1
        assert n != 2 * (n-1) + QQ(1,2)
    print('Exact elimination, unique real root and every binary cycle observation verified '
          'at degrees 3, 5, 7, 11 and 19.')


if __name__ == '__main__':
    check_formulations()
    binary_cycles()
