"""Replay the three-triple four-row classification in rational arithmetic.

Run: uv run --no-project --with z3-solver python examples/four_row_three_triples.py
"""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from z3 import sat, unsat

from four_row_check import feasibility


PAIRS = tuple(combinations(range(4), 2))
TRIPLES = tuple(tuple(r for r in range(4) if r != j) for j in (1, 2, 3))
OBSTRUCTIONS = (
    [(1, None, 1, 1), (1, 2, None, 3), (1, 1, 1, None),
     (3, 1, None, None), (1, None, 2, None)],
    [(1, None, 2, 1), (1, 1, None, 1), (1, 3, 3, None),
     (1, None, None, 3), (None, 3, 1, None)],
    [(1, None, 2, 1), (1, 3, None, 3), (1, 2, 3, None),
     (None, 3, 1, None), (None, 1, None, 3), (None, None, 1, 3)],
)


def positive_fill(values, leaf):
    """Return a product via positive column scales and affine row functions."""
    other_leaves = sorted({1, 2, 3} - {leaf})
    large = 1
    while True:
        scales = [v.get(leaf, large) for v in values]
        parameters = [F(v[0], scale) for v, scale in zip(values[:3], scales[:3])]
        intercept = {0: F(0), leaf: F(1)}
        slope = {0: F(1), leaf: F(0)}
        for j in other_leaves:
            i, k = (index for index, v in enumerate(values[:3]) if j in v)
            if parameters[i] == parameters[k]:
                break
            y_i, y_k = F(values[i][j], scales[i]), F(values[k][j], scales[k])
            slope[j] = (y_i - y_k) / (parameters[i] - parameters[k])
            intercept[j] = y_i - parameters[i] * slope[j]
        if all(slope.get(j, 0) > 0 for j in other_leaves):
            for v, scale in zip(values[3:], scales[3:]):
                j, = set(v) - {leaf}
                parameters.append((F(v[j], scale) - intercept[j]) / slope[j])
            completed = [[scale * (intercept[i] + slope[i] * t) for i in range(4)]
                         for scale, t in zip(scales, parameters)]
            if all(min(col) > 0 for col in completed):
                return completed
        large *= 2


def main():
    for matrix in OBSTRUCTIONS:
        assert feasibility(matrix, False) == sat
        assert feasibility(matrix, True) == unsat
    rng = Random(270311)
    good, bad = 0, 0
    for counts in product(range(3), repeat=6):
        pairs = [p for p, n in zip(PAIRS, counts) for _ in range(n)]
        common = {j for j in (1, 2, 3) if all(j in pair for pair in pairs)}
        spokes = {p[1] for p in pairs if p[0] == 0}
        nonspokes = {p for p in pairs if p[0] != 0}
        obstructed = (len(spokes) >= 2 or
                      any(j not in p for j in spokes for p in nonspokes) or
                      len(nonspokes) == 3)
        assert bool(common) != obstructed
        if obstructed:
            bad += 1
            continue
        good += 1
        supports = [*TRIPLES, *pairs]
        for values in ([{i: 1 for i in s} for s in supports],
                       [{i: F(rng.randint(1, 100), rng.randint(1, 30)) for i in s}
                        for s in supports]):
            completed = positive_fill(values, min(common))
            assert all(value == column[i] for observed, column in zip(values, completed)
                       for i, value in observed.items())
    assert (good, bad) == (73, 656)
    print('Three signed-only obstructions verified by exact real feasibility.')
    print('73 good and 656 obstructed multiplicity vectors for each fixed center.')
    print('146 strictly positive rational completions reconstructed and checked.')


if __name__ == '__main__':
    main()
