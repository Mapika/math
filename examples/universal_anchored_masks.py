"""Exact finite checks for recognizing universal anchored positive masks.

Run with python3 examples/universal_anchored_masks.py (standard library).
"""

from collections import Counter
from itertools import product


def acyclic_partition(arcs, colors):
    """Kahn's algorithm on the union of the two monochromatic subgraphs."""
    successors = [[] for _ in colors]
    indegree = [0] * len(colors)
    for u, v in arcs:
        if colors[u] == colors[v]:
            successors[u].append(v)
            indegree[v] += 1
    todo = [i for i, degree in enumerate(indegree) if degree == 0]
    visited = 0
    while todo:
        u = todo.pop()
        visited += 1
        for v in successors[u]:
            indegree[v] -= 1
            if indegree[v] == 0:
                todo.append(v)
    return visited == len(colors)


def variable_orientations():
    p, q, r, s, a, b, c, e = range(8)
    edges = [(p, q), (r, s), (q, a), (a, r), (s, b),
             (b, p), (q, c), (c, s), (r, e), (e, p)]
    distribution = Counter()
    for reverse in product((0, 1), repeat=len(edges)):
        arcs = [edge[::-1] if flip else edge for edge, flip in zip(edges, reverse)]
        allowed = []
        for value in (0, 1):
            colors = [0] * 4 + [value] * 2 + [1 - value] * 2
            if acyclic_partition(arcs, colors):
                allowed.append(value)
        distribution[tuple(allowed)] += 1
    assert distribution == {(0, 1): 960, (0,): 32, (1,): 32}
    print('The 1,024 orientations of the Boolean variable graph permit both '
          'values in 960 cases and each single value in 32 cases.')


def cross_directions():
    distribution = Counter()
    for entries in product((0, 1), repeat=9):
        cells = 0
        for row, col in product(range(3), repeat=2):
            other_in_row = {entries[3 * row + j] for j in range(3) if j != col}
            other_in_col = {entries[3 * i + col] for i in range(3) if i != row}
            if len(other_in_row) == len(other_in_col) == 1:
                cells += 1
        distribution[cells] += 1
    assert distribution == {1: 234, 3: 240, 5: 36, 9: 2}
    print('Every one of the 512 cross-direction matrices certifies an '
          'extension of the two different terminal colors.')


def paley_split():
    tournament = [(u, (u + difference) % 7)
                  for u in range(7) for difference in (1, 2, 4)]
    assert not any(acyclic_partition(tournament, colors)
                   for colors in product((0, 1), repeat=7))
    # Zero retains incoming arcs. New vertex seven carries its outgoing arcs.
    arcs = [(7 if u == 0 else u, v) for u, v in tournament] + [(0, 7)]
    feasible = Counter()
    for colors in product((0, 1), repeat=8):
        if acyclic_partition(arcs, colors):
            feasible[colors[0], colors[7]] += 1
    assert feasible == {(0, 1): 6, (1, 0): 6}
    print('All 128 colorings fail on the Paley tournament. Among the 256 '
          'colorings after splitting, exactly six fit each opposite pair.')


if __name__ == '__main__':
    variable_orientations()
    cross_directions()
    paley_split()
