"""Exact checks of the anchored four-row completion and orientation criteria.

Run with Python 3.10 or later. Each possible arc i→j is a column observing
1 in row i and 3 in row j, in addition to one fully observed all-ones column.
"""

from fractions import Fraction
from itertools import combinations, permutations, product

ARCS = tuple(permutations(range(4), 2))
EDGES = tuple(combinations(range(4), 2))
ARC_BIT = {arc: 1 << index for index, arc in enumerate(ARCS)}


def samples(points):
    """Take every event in [0,1] and a point between successive events."""
    points = sorted({Fraction(0), Fraction(1)} | {p for p in points if 0 <= p <= 1})
    return points + [(a + b) / 2 for a, b in zip(points, points[1:])]


def attainable_arc_sets():
    # The four normalized row coordinates in sorted order are 0,x,y,1.
    affine = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    lines = set()
    for i, j in ARCS:
        for multiplier, level in ((1, 0), (3, 0), (3, 2)):
            a, b, c = [multiplier*p-q for p, q in zip(affine[i], affine[j])]
            if a or b:
                lines.add((a, b, c-level))
    # Include all four boundaries of the unit square and y=x.
    lines.update(((1, 0, 0), (1, 0, -1), (0, 1, 0), (0, 1, -1), (1, -1, 0)))
    xs = {Fraction(-c, a) for a, b, c in lines if not b}
    for (a, b, c), (d, e, f) in combinations(lines, 2):
        if a*e != d*b:
            xs.add(Fraction(b*f-e*c, a*e-d*b))
    order_masks = set()
    for x in samples(xs):
        ys = {-(a*x+c)/b for a, b, c in lines if b}
        for y in samples(ys):
            if y < x:
                continue
            t = (Fraction(0), x, y, Fraction(1))
            allowed = []
            for i, j in ARCS:
                difference = 3*t[i]-t[j]
                if t[i] != t[j] and (difference <= 0 or difference >= 2):
                    allowed.append((i, j))
            order_masks.add(tuple(allowed))
    maximal_candidates = set()
    for order in permutations(range(4)):
        for allowed in order_masks:
            maximal_candidates.add(sum(ARC_BIT[order[i], order[j]] for i, j in allowed))
    return {digraph for digraph in range(1 << len(ARCS))
            if any(digraph & allowed == digraph for allowed in maximal_candidates)}


def acyclic(digraph, vertices):
    """A topological order exists exactly when the induced digraph is acyclic."""
    return any(all(not (digraph & ARC_BIT[j, i]) for i, j in combinations(order, 2))
               for order in permutations(vertices))


def two_dicolorable(digraph):
    for bits in range(8):  # Put vertex 3 in the second class by symmetry.
        left = [i for i in range(4) if bits & (1 << i)]
        right = [i for i in range(4) if i not in left]
        if acyclic(digraph, left) and acyclic(digraph, right):
            return True
    return False


def orientations(counts):
    choices = []
    for (i, j), count in zip(EDGES, counts):
        forward, reverse = ARC_BIT[i, j], ARC_BIT[j, i]
        choices.append(((0,), (forward, reverse), (forward, reverse, forward | reverse))[count])
    return (sum(directions) for directions in product(*choices))


def contains_obstruction(counts):
    multiplicity = dict(zip(EDGES, counts))
    def count(i, j):
        return multiplicity[tuple(sorted((i, j)))]
    for leaves in combinations(range(4), 3):
        if all(count(i, j) == 2 for i, j in combinations(leaves, 2)):
            return True
        center, = set(range(4)).difference(leaves)
        if (all(count(center, i) == 2 for i in leaves)
                and all(count(i, j) >= 1 for i, j in combinations(leaves, 2))):
            return True
    return False


if __name__ == '__main__':
    feasible = attainable_arc_sets()
    colorable = {digraph for digraph in range(1 << len(ARCS)) if two_dicolorable(digraph)}
    assert feasible == colorable
    bad = 0
    for counts in product(range(3), repeat=len(EDGES)):
        is_bad = any(d not in feasible for d in orientations(counts))
        assert is_bad == contains_obstruction(counts), counts
        bad += is_bad
    print(f'{len(feasible)} of 4096 directed data sets have nonnegative rank-two completions.')
    print(f'{bad} of 729 pair-multiplicity masks admit a failing assignment.')
