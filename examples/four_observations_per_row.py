"""Exact checks of the four-by-three observation-degree reduction (Python 3.10+)."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product

BLOCK_ROWS = ((F(2, 5), 1), (F(1, 5), 3), (1, 0))
BLOCK_COLUMNS = ((2, F(1, 5)), (1, F(3, 5)), (0, 1))
BLOCK = ((1, 1, 1), (1, 2, 3), (2, 1, None))


def dot(row, column):
    return sum(a * b for a, b in zip(row, column))


def determinant(rows):
    (a, b), (c, d) = rows
    return a * d - b * c


def solve(rows, values):
    (a, b), (c, d) = rows
    u, v = values
    denominator = determinant(rows)
    return F(d * u - b * v, denominator), F(a * v - c * u, denominator)


def build(edges):
    occurrences = defaultdict(list)
    for j, edge in enumerate(edges):
        assert len(set(edge)) == 3
        for v in edge:
            occurrences[v].append(j)
    parents, leaves, roots, levels = {}, {}, {}, {}
    for index, (vertex, incident) in enumerate(sorted(occurrences.items())):
        assert len(incident) == 4
        root = 7 * index
        for k in range(7):
            i = root + k
            roots[i] = vertex
            levels[i] = (k + 1).bit_length() - 1
            if k:
                parents[i] = root + (k - 1) // 2
        for offset, j in enumerate(incident):
            leaves[vertex, j] = root + 3 + offset
    cycles = [tuple(leaves[v, j] for v in edge) for j, edge in enumerate(edges)]

    n = len(roots)
    obs = {(3 * i + r, 3 * i + c): value
           for i in range(n) for r, row in enumerate(BLOCK)
           for c, value in enumerate(row) if value is not None}
    for child, parent in parents.items():
        obs[3 * parent + 2, 3 * child + 2] = 1
    for j, cycle in enumerate(cycles):
        for k in range(3):
            c = 3 * n + 3 * j + k
            obs[3 * cycle[k] + 2, c] = 1
            obs[3 * cycle[(k + 1) % 3] + 2, c] = 3
    assert max(Counter(r for r, c in obs).values()) == 4
    assert max(Counter(c for r, c in obs).values()) == 3
    assert set(obs.values()) == {1, 2, 3}
    return parents, roots, levels, cycles, obs


def check(edges, coloring=None):
    parents, roots, levels, cycles, obs = build(edges)
    n = len(roots)
    magnitudes = [1] * n
    if coloring is not None:
        colors = [coloring[roots[i]] ^ (levels[i] % 2) for i in range(n)]
        for cycle in cycles:
            assert len({colors[i] for i in cycle}) == 2
            for k, i in enumerate(cycle):
                j = cycle[(k + 1) % 3]
                if colors[i] == colors[j]:
                    magnitudes[j] = 3

    rows, columns = [], []
    for i in range(n):
        if coloring is None:
            # e1 maps to (1,i); the other exposed vector is perpendicular.
            second_coordinate = parents[i] - i if i in parents else 1
            gauge = ((1, i), (0, second_coordinate))
        else:
            u = magnitudes[i]
            reciprocal_v = magnitudes[parents[i]] if i in parents else 1
            gauge = ((u, 0), (0, reciprocal_v))
            if colors[i]:
                gauge = tuple(row[::-1] for row in gauge)
        rows.extend(tuple(dot(row, col) for col in zip(*gauge)) for row in BLOCK_ROWS)
        columns.extend(solve(gauge, col) for col in BLOCK_COLUMNS)
    for cycle in cycles:
        for k, i in enumerate(cycle):
            j = cycle[(k + 1) % 3]
            pair = rows[3 * i + 2], rows[3 * j + 2]
            if determinant(pair):
                column = solve(pair, (1, 3))
            else:
                column = (1, 1)
            columns.append(column)

    for (r, c), value in obs.items():
        assert dot(rows[r], columns[c]) == value
    assert all(dot(rows[3 * i + 2], columns[3 * i + 2]) == 0 for i in range(n))
    if coloring is not None:
        assert min(min(v) for v in rows + columns) >= 0
    return n, len(obs)


def main():
    yes = [(i, 5 + (i + a) % 5, 10 + (i + 2 * a) % 5)
           for a in range(4) for i in range(5)]
    coloring = [0] * 10 + [1] * 5
    assert check(yes) == check(yes, coloring)

    fano = [(i, (i + 1) % 7, (i + 3) % 7) for i in range(7)]
    for colors in product(range(2), repeat=7):
        assert any(len({colors[v] for v in e}) == 1 for e in fano)
    # Three Fano planes plus matching triples is linear, 3-uniform, 4-regular.
    no = [tuple(v + base for v in e) for base in (0, 7, 14) for e in fano]
    no.extend((v, v + 7, v + 14) for v in range(7))
    for edges in (yes, no):
        assert len({tuple(sorted((u, v))) for e in edges for u, v in
                    ((e[0], e[1]), (e[0], e[2]), (e[1], e[2]))}) == 3 * len(edges)
    print('YES hypergraph, signed and nonnegative witnesses:', check(yes, coloring))
    print('NO hypergraph, signed witness:', check(no))
    print('Reported pairs count blocks and checked observations.')


if __name__ == '__main__':
    main()
