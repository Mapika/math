"""Test the positive-observation mask criterion on all arrays over {1, 3, ?}.

The exact plane sweep permits unrestricted real missing entries in the signed
test and nonnegative real missing entries in the other test. Columns are
unordered to reduce the enumeration. In each chart x_i = s*x_j + t*x_k,
zero and the observed values generate the boundary lines. The rational sweep
visits every vertex, each open segment or ray, and every open region.
Run from the repository root with python3 examples/positive_completion.py.
"""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, lcm


def representatives(coordinates):
    """Visit every point and every complementary interval on the real line."""
    points = sorted(set(coordinates))
    yield points[0] - 1
    for left, right in zip(points, points[1:]):
        yield left
        yield (left + right) / 2
    yield points[-1]
    yield points[-1] + 1


def chart_samples(values):
    lines = set()
    critical = set()
    for u, v, w in product(values, repeat=3):
        if v:
            lines.add((Fraction(-u, v), Fraction(w, v)))
        elif u:
            critical.add(Fraction(w, u))
    for (m, b), (p, q) in combinations(lines, 2):
        if m != p:
            critical.add((q - b) / (m - p))

    for s in representatives(critical):
        heights = (m * s + b for m, b in lines)
        for t in representatives(heights):
            # Clear denominators once so each column test uses integers.
            scale = lcm(s.denominator, t.denominator)
            yield scale, int(s * scale), int(t * scale)


def fits_column(target, lower, coefficients, scale):
    """Return signed and nonnegative feasibility for a fixed graph plane."""
    fixed = sum(c * value for c, value in zip(coefficients, lower)
                if value is not None)
    free = [c for c, value in zip(coefficients, lower) if value is None and c]
    if target is None:
        return True, fixed >= 0 or any(c > 0 for c in free)
    residual = scale * target - fixed
    if residual == 0:
        return True, True
    return bool(free), any(c * residual > 0 for c in free)


def column_feasibility(columns, values):
    # A plane is represented by the bit set of partial columns it can fit.
    signed_sets = set()
    nonnegative_sets = set()
    samples = list(chart_samples(values))
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        for scale, s, t in samples:
            signed = nonnegative = 0
            for index, column in enumerate(columns):
                real_ok, nonnegative_ok = fits_column(
                    column[i], (column[j], column[k]), (s, t), scale
                )
                if real_ok:
                    signed |= 1 << index
                if nonnegative_ok:
                    nonnegative |= 1 << index
            signed_sets.add(signed)
            nonnegative_sets.add(nonnegative)
    return (supporting_planes(signed_sets, len(columns)),
            supporting_planes(nonnegative_sets, len(columns)))


def supporting_planes(sets, column_count):
    # If one plane fits a superset of another plane's columns, the latter
    # can be dropped. Transpose to a bit set of eligible planes per column.
    maximal = []
    for candidate in sorted(sets, key=int.bit_count, reverse=True):
        if not any(candidate & existing == candidate for existing in maximal):
            maximal.append(candidate)
    return [sum(1 << i for i, plane in enumerate(maximal) if plane & (1 << column))
            for column in range(column_count)]


def predicted_bad(mask):
    full = mask.count(7)
    pair_counts = [mask.count(pair) for pair in (3, 5, 6)]
    return (full >= 2 and any(pair_counts)) or (full >= 1 and min(pair_counts) >= 2)


def check_width(width, signed, nonnegative, masks):
    failures = set()
    counts = [0, 0, 0]

    def visit(start, real_planes, nonnegative_planes, chosen):
        if len(chosen) == width:
            if nonnegative_planes:
                counts[0] += 1
            elif real_planes:
                counts[1] += 1
                failures.add(tuple(sorted(masks[i] for i in chosen)))
            else:
                counts[2] += 1
            return
        for i in range(start, len(masks)):
            visit(i, real_planes & signed[i], nonnegative_planes & nonnegative[i],
                  chosen + (i,))

    visit(0, -1, -1, ())
    expected = {mask for mask in combinations_with_replacement(range(8), width)
                if predicted_bad(mask)}
    assert failures == expected, (failures - expected, expected - failures)
    assert sum(counts) == comb(len(masks) + width - 1, width)
    print(width, sum(counts), *counts, len(failures))


def main():
    columns = list(product((1, 3, None), repeat=3))
    masks = [sum(1 << i for i, value in enumerate(column) if value is not None)
             for column in columns]
    # Zero enters the chart-line equations for missing coordinates.
    signed, nonnegative = column_feasibility(columns, (0, 1, 3))
    print("width arrays nonnegative signed_only no_signed bad_masks")
    for width in range(3, 8):
        check_width(width, signed, nonnegative, masks)


if __name__ == "__main__":
    main()
