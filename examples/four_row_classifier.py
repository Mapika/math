"""Decide universal nonnegative rank-two feasibility of a four-row positive mask.

A column support is an integer from 0 to 15. Bit i selects row i, counted from
zero. classify([7, 11, 13, 14]) returns 'bad': all four diagonal entries can
be missing in a signed-completable example with no nonnegative completion.
Run without arguments for the exhaustive finite catalogue.
"""

from collections import Counter
from itertools import combinations, permutations, product
import sys

from anchored_pairs import EDGES, contains_obstruction


ROWS = tuple(range(4))
PAIRS = tuple((1 << i) | (1 << j) for i, j in EDGES)
TRIPLES = tuple(15 ^ (1 << i) for i in ROWS)
SUPPORTS = PAIRS + TRIPLES + (15,)


def pair(i, j):
    return (1 << i) | (1 << j)


def two_triple_failure(first, second, counts):
    common = first & second
    if not counts[common]:
        return False
    shared = [i for i in ROWS if common & (1 << i)]
    exclusive = [i for i in ROWS if i not in shared]
    outside = pair(*exclusive)
    for v in exclusive:
        if all(counts[pair(u, v)] >= 2 for u in shared):
            return True
    for u, other in permutations(shared):
        if all(counts[pair(u, v)] >= 2 for v in exclusive):
            if counts[outside] >= 2:
                return True
            if counts[outside] and all(counts[pair(other, v)] for v in exclusive):
                return True
    return False


def fails(counts):
    """The case rules. counts is indexed directly by four-bit support."""
    pairs = [s for s in PAIRS if counts[s]]
    triples = [s for s in TRIPLES if counts[s]]
    if counts[15] >= 2:
        return bool(pairs or triples)
    if counts[15] == 1:
        if len(triples) >= 2:
            return True
        if not triples:
            return contains_obstruction(tuple(min(2, counts[s]) for s in PAIRS))
        t = triples[0]
        if counts[t] >= 2:
            return bool(pairs)
        return any((s & t) == s for s in pairs)
    if not triples:
        return False
    if len(triples) == 1:
        t = triples[0]
        internal = [s for s in PAIRS if (s & t) == s]
        if counts[t] >= 2:
            return any(counts[s] for s in internal)
        return all(counts[s] >= 2 for s in internal)
    if len(triples) == 4 or any(counts[t] >= 2 for t in triples):
        return True
    if len(triples) == 2:
        return two_triple_failure(*triples, counts)
    center = triples[0] & triples[1] & triples[2]
    common_leaf = 15 ^ center
    for s in pairs:
        common_leaf &= s
    return not common_leaf


def classify(columns):
    counts = [0] * 16
    for support in columns:
        if not isinstance(support, int) or not 0 <= support <= 15:
            raise ValueError('column supports must be integers from 0 to 15')
        counts[support] = min(2, counts[support] + 1)
    return 'bad' if fails(counts) else 'good'


def permuted(columns, order):
    return tuple(sorted(sum(1 << order[i] for i in ROWS if col & (1 << i))
                        for col in columns))


def catalogue():
    """Check monotonicity under adding whole columns and group the minimal masks."""
    outcomes = {}
    minimal = []
    for vector in product(range(3), repeat=len(SUPPORTS)):
        counts = [0] * 16
        for support, multiplicity in zip(SUPPORTS, vector):
            counts[support] = multiplicity
        bad = fails(counts)
        outcomes[vector] = bad
        has_bad_predecessor = False
        for i, n in enumerate(vector):
            if n and outcomes[vector[:i] + (n-1,) + vector[i+1:]]:
                has_bad_predecessor = True
                break
        if has_bad_predecessor and not bad:
            raise AssertionError(('adding a whole column removed every obstruction', vector))
        if bad and not has_bad_predecessor:
            minimal.append(tuple(s for s, n in zip(SUPPORTS, vector) for _ in range(n)))
    row_orders = tuple(permutations(ROWS))
    orbits = {min(permuted(cols, order) for order in row_orders) for cols in minimal}
    reconstructed = {permuted(cols, order) for cols in orbits for order in row_orders}
    assert reconstructed == {tuple(sorted(cols)) for cols in minimal}
    print(f'{len(outcomes)} clipped labeled masks: {sum(outcomes.values())} bad, '
          f'{len(outcomes) - sum(outcomes.values())} good.')
    print(f'{len(minimal)} inclusion-minimal bad labeled masks; '
          f'{len(orbits)} up to row permutations.')
    print('Minimal types by width:', dict(sorted(Counter(map(len, orbits)).items())))
    print('Largest necessary witness width:', max(map(len, minimal)))
    return orbits


if __name__ == '__main__':
    if len(sys.argv) > 1:
        print(classify(int(s, 0) for s in sys.argv[1:]))
    else:
        catalogue()
