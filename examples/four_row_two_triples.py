"""Exact examples for four-row masks with distinct triples 123 and 124.

Run with uv run --no-project --with z3-solver python examples/four_row_two_triples.py
"""

from fractions import Fraction
from itertools import product

from z3 import sat, unsat

from four_row_check import feasibility


def count_masks():
    bad_masks = set()
    for counts in product(range(3), repeat=6):
        common, p13, p14, p23, p24, p34 = counts
        first = (p13 == p23 == 2 or p14 == p24 == 2)
        second = p34 == 2 and (p13 == p14 == 2 or p23 == p24 == 2)
        third = p34 and ((p13 == p14 == 2 and p23 and p24) or
                         (p23 == p24 == 2 and p13 and p14))
        bad = bool(common and (first or second or third))
        matching = (p13 < 2 and p24 < 2) or (p14 < 2 and p23 < 2)
        three_together = any(p < 2 and q < 2 and (p34 == 0 or (p34 == 1 and min(p, q) == 0))
                             for p, q in ((p13, p14), (p23, p24)))
        assert bad != (not common or matching or three_together), counts
        if bad:
            bad_masks.add(counts)
    minimal = [counts for counts in bad_masks if not any(
        smaller != counts and all(a <= b for a, b in zip(smaller, counts)) for smaller in bad_masks
    )]
    assert len(bad_masks) == 122 and len(minimal) == 6
    print("729 pair masks: 607 constructive, 122 obstructed; six labeled minimal masks.")


def pair(i, j, a, b):
    column = [None] * 4
    column[i-1], column[j-1] = a, b
    return tuple(column)


def both(i, j, scale=3):
    return [pair(i, j, 1, scale), pair(i, j, scale, 1)]


def check_bad_examples():
    a = (1, 1, 1, None)
    examples = [
        [a, (1, 3, None, 1), pair(1, 2, 3, 1), *both(1, 3), *both(2, 3)],
        [a, (1, 1, None, 1), pair(1, 2, 1, 2), *both(1, 3), *both(1, 4), *both(3, 4)],
        [a, (1, 2, None, 1), pair(1, 2, 4, 1), *both(1, 3, 10), *both(1, 4, 10),
         pair(2, 3, 10, 1), pair(2, 4, 1, 10), pair(3, 4, 10, 1)],
    ]
    # Positive column rescaling gives integer observations for the rational third example.
    for example in examples:
        assert feasibility(example, False) == sat
        assert feasibility(example, True) == unsat
    print("All three obstruction examples checked by vanishing of all 3-by-3 minors over the reals.")


def interpolate(x, y, u, v):
    slope = (v-y)/(u-x)
    return (y-slope*x, slope)


def check_tied_exclusive_pair():
    # Rows 2, 3, 4 share a class. Data on 34 tie only in the limit; their
    # actual normalized values differ because the two triples have different slopes.
    delta = Fraction(1, 1000)
    t = (1-delta, delta**2, delta**3, delta)
    a = interpolate(t[0], 2, t[1], 3)
    b = interpolate(t[0], 5, t[1], 11)
    scale = (1, 1, 7/(a[0]+a[1]*t[2]), 13/(b[0]+b[1]*t[3]))
    assert Fraction(77, 1)/Fraction(7, 3) == Fraction(39, 1)/Fraction(13, 11)
    assert 77/scale[2] != 39/scale[3]
    pairs = [*both(1, 3, 20), *both(1, 4, 20), pair(2, 3, 4, 1),
             pair(3, 4, 77, 39), pair(1, 2, 5, 1)]
    columns = [((2, 3, 7, None), a), ((5, 11, None, 13), b)]
    for data in pairs:
        i, j = [r for r in range(4) if data[r] is not None]
        f = interpolate(t[i], Fraction(data[i])/scale[i], t[j], Fraction(data[j])/scale[j])
        columns.append((data, f))
    for data, (intercept, slope) in columns:
        filled = [s*(intercept+slope*p) for s, p in zip(scale, t)]
        assert all(v > 0 for v in filled)
        assert all(v is None or v == fitted for v, fitted in zip(data, filled))
    print("Positive rational factors fit the limiting-tie example, including both orders on 13 and 14.")


if __name__ == "__main__":
    count_masks()
    check_bad_examples()
    check_tied_exclusive_pair()
