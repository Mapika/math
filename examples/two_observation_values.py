"""Verify the two observation symbols and reduction in Q(sqrt(5)).

Run from the repository root with
uv run --no-project --python 3.12 --with sympy==1.14.0 python examples/two_observation_values.py
"""

from itertools import product
from sympy import QQ, sqrt

from four_observations_per_row import build, determinant, dot


FIELD = QQ.algebraic_field(sqrt(5))
ONE = FIELD.one
ZERO = FIELD.zero
PHI = FIELD.from_sympy((1 + sqrt(5)) / 2)
BLOCK_ROWS = ((ZERO, PHI), (ONE / PHI, ONE), (ONE, ZERO))
BLOCK_COLUMNS = ((PHI, ONE / PHI), (ONE, ONE), (ZERO, ONE))
BLOCK = ((ONE, PHI, PHI), (PHI, PHI, ONE), (PHI, ONE, ZERO))


def solve(rows, values):
    (a, b), (c, d) = rows
    u, v = values
    denominator = determinant(rows)
    return (d * u - b * v) / denominator, (a * v - c * u) / denominator


def check_pivots():
    symbols = (ONE, PHI)
    forcing = []
    for exponents in product(range(2), repeat=8):
        a, b, c, d, e, f, g, h = (symbols[i] for i in exponents)
        if a * d != b * c and g * d * e + h * a * f == g * b * f + h * c * e:
            forcing.append(exponents)
    assert len(forcing) == 4
    for i, row in enumerate(BLOCK_ROWS):
        assert tuple(dot(row, c) for c in BLOCK_COLUMNS) == BLOCK[i]
    return len(forcing)


def check(edges, colors=None):
    parents, roots, levels, cycles, original = build(edges)
    n = len(roots)
    row_scale = [ONE] * n
    if colors is not None:
        axes = [colors[roots[i]] ^ (levels[i] % 2) for i in range(n)]
        for cycle in cycles:
            same = [(i, j) for i, j in zip(cycle, cycle[1:] + cycle[:1]) if axes[i] == axes[j]]
            assert len(same) == 1
            row_scale[same[0][1]] = PHI

    rows, cols = [], []
    for i in range(n):
        if colors is None:
            gauge = ((ONE, FIELD(i)), (ZERO, FIELD(parents[i] - i) if i in parents else ONE))
        else:
            gauge = ((row_scale[i], ZERO), (ZERO, row_scale[parents[i]] if i in parents else ONE))
            if axes[i]:
                gauge = tuple(row[::-1] for row in gauge)
        rows.extend(tuple(dot(row, column) for column in zip(*gauge)) for row in BLOCK_ROWS)
        cols.extend(solve(gauge, column) for column in BLOCK_COLUMNS)
    for cycle in cycles:
        for i, j in zip(cycle, cycle[1:] + cycle[:1]):
            observed_rows = rows[3 * i + 2], rows[3 * j + 2]
            cols.append(solve(observed_rows, (ONE, PHI)) if determinant(observed_rows) else (ONE, ONE))

    values = set()
    for (i, j), previous in original.items():
        if i // 3 == j // 3:
            observed = BLOCK[i % 3][j % 3]
        else:
            observed = ONE if previous == 1 else PHI
        values.add(observed)
        assert dot(rows[i], cols[j]) == observed
    assert values == {ONE, PHI}
    assert all(dot(rows[3*i+2], cols[3*i+2]) == ZERO for i in range(n))
    if colors is not None:
        assert all(FIELD.to_sympy(v).is_nonnegative for v in {x for row in rows + cols for x in row})
    return len(original)


def main():
    assert check_pivots() == 4
    yes = [(i, 5 + (i + a) % 5, 10 + (i + 2 * a) % 5) for a in range(4) for i in range(5)]
    fano = [(i, (i + 1) % 7, (i + 3) % 7) for i in range(7)]
    no = [tuple(x + base for x in edge) for base in (0, 7, 14) for edge in fano]
    no.extend((i, i + 7, i + 14) for i in range(7))
    assert check(yes) == check(yes, [0]*10 + [1]*5) == 1050
    assert check(no) == 1470
    print('4 of 256 binary 3-by-3 assignments force the missing zero at the golden ratio.')
    print('Exact arithmetic in Q(√5) fits all 1,050 YES observations and all 1,470 NO observations in the signed witness.')


if __name__ == '__main__':
    main()
