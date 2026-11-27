"""Decide positive-data nonnegative rank-two completion after pruning paths.

Input to feasible() is a dictionary from (row, column) to a positive rational.
Run the checks with uv run --no-project --with z3-solver python <this file>.
"""

from collections import defaultdict, deque
from fractions import Fraction
from itertools import product

from z3 import And, Or, Real, RealVal, SolverFor, sat, unsat


def branch_paths(observations):
    """Return the branch vertices and the paths of at most three edges between them."""
    graph = defaultdict(dict)
    for (row, col), value in observations.items():
        value = Fraction(value)
        if value <= 0:
            raise ValueError("observations must be positive")
        u, v = (0, row), (1, col)
        graph[u][v] = graph[v][u] = value

    leaves = deque(v for v in graph if len(graph[v]) < 2)
    while leaves:
        v = leaves.popleft()
        for u in graph.pop(v):
            del graph[u][v]
            if len(graph[u]) == 1:
                leaves.append(u)

    branches = [v for v in graph if len(graph[v]) >= 3]
    seen = set()
    paths = []
    for start in branches:
        for neighbor in graph[start]:
            if (start, neighbor) in seen:
                continue
            u, v = start, neighbor
            labels = []
            while True:
                seen.update(((u, v), (v, u)))
                labels.append(graph[u][v])
                if len(graph[v]) >= 3:
                    break
                u, v = v, next(w for w in graph[v] if w != u)
            if len(labels) <= 3:
                paths.append((start, v, labels))
    return branches, paths


def dot(u, v):
    return u[0]*v[0] + u[1]*v[1]


def path_condition(u, v, labels):
    """Exact condition with two nonzero nonnegative endpoints, including axes."""
    a, *rest = [RealVal(str(value)) for value in labels]
    if not rest:
        return dot(u, v) == a
    b = rest[0]
    if len(rest) == 1:
        p, q = [a*y-b*x for x, y in zip(u, v)]
        return Or(p*q < 0, And(p == 0, u[0] > 0), And(q == 0, u[1] > 0))
    if len(rest) == 2:
        c = rest[1]
        # One zero endpoint coordinate removes the finite upper bound.
        # A common singleton support imposes the corresponding lower bound.
        return And(
            Or(b*u[0]*v[0] <= a*c, b*u[1]*v[1] <= a*c),
            Or(u[0] > 0, v[0] > 0, b*u[1]*v[1] >= a*c),
            Or(u[1] > 0, v[1] > 0, b*u[0]*v[0] >= a*c),
        )
    return True


def vector(solver, name):
    u = Real(name + "_0"), Real(name + "_1")
    solver.add(u[0] >= 0, u[1] >= 0, sum(u) > 0)
    return u


def decided(solver):
    result = solver.check()
    if result == sat:
        return True
    if result == unsat:
        return False
    raise RuntimeError(solver.reason_unknown())


def feasible(observations):
    branches, paths = branch_paths(observations)
    solver = SolverFor("QF_NRA")
    values = {v: vector(solver, f"b{i}") for i, v in enumerate(branches)}
    for u, v, labels in paths:
        solver.add(path_condition(values[u], values[v], labels))
    return decided(solver)


def check_pinned():
    count = 0
    endpoints = ((1, 0), (0, 2), (1, 1), (2, 3))
    for u, v in product(endpoints, repeat=2):
        for length in (2, 3, 4):
            for labels in product((1, 3), repeat=length):
                direct = SolverFor("QF_NRA")
                verts = [u] + [vector(direct, f"p{i}") for i in range(length-1)] + [v]
                for a, x, y in zip(labels, verts, verts[1:]):
                    direct.add(dot(x, y) == a)
                formula = SolverFor("QF_NRA")
                formula.add(path_condition(u, v, labels))
                assert decided(formula) == decided(direct), (u, v, labels)
                count += 1
    print(f"Direct nonlinear feasibility agrees on {count} pinned paths.")


def check_graphs():
    # The last corner is forced to −5/3 in the first matrix and zero in the second.
    def with_corner_missing(rows):
        return {(i, j): value for i, row in enumerate(rows) for j, value in enumerate(row)
                if value is not None}

    negative = with_corner_missing([[1, 3, 3], [3, 3, 1], [3, 1, None]])
    boundary = with_corner_missing([[1, 1, 1], [1, 2, 3], [2, 1, None]])
    assert not feasible(negative)
    assert feasible(boundary)
    # Connect these two degree-two corners by a path long enough to be deleted.
    detour = {(2, 3): 7, (3, 3): 2, (3, 4): 5, (4, 4): 1, (4, 2): 3}
    for instance, expected in ((negative, False), (boundary, True)):
        attached = instance | detour | {(5, 4): 19}
        branches, paths = branch_paths(attached)
        assert len(branches) == 6 and len(paths) == len(instance)
        assert feasible(attached) == expected
    cycle = {(0, 0): 1, (0, 1): 3, (1, 0): 5, (1, 1): 2}
    assert branch_paths(cycle) == ([], []) and feasible(cycle)
    print("Verified feasible and infeasible pivots, long detours, a leaf, and a pure cycle.")

    # Replace the six edges of K4 by paths on two row and two column branch vertices.
    observations = {}
    branches = [(0, "a"), (0, "b"), (1, "c"), (1, "d")]
    for i, u in enumerate(branches):
        for j, v in enumerate(branches[:i]):
            length = 2 if u[0] == v[0] else 3
            path = [u] + [((u[0]+k) % 2, (i, j, k)) for k in range(1, length)] + [v]
            for k, (x, y) in enumerate(zip(path, path[1:])):
                row, col = (x, y) if x[0] == 0 else (y, x)
                observations[row[1], col[1]] = Fraction(1+i+j+k, 1+k)
    actual, paths = branch_paths(observations)
    assert set(actual) == set(branches) and sorted(len(p) for _, _, p in paths) == [2, 2, 3, 3, 3, 3]
    # Check that a single set of rational scales fits all strict path tests.
    factors = {}
    for i, u in enumerate(branches, 1):
        scale = Fraction(10)**i
        factors[u] = (scale, 1/scale) if u[0] == 0 else (1/scale, scale)
    for u, v, labels in paths:
        x, y = factors[u], factors[v]
        a, b = labels[:2]
        if len(labels) == 2:
            assert (a*y[0]-b*x[0]) * (a*y[1]-b*x[1]) < 0
        else:
            assert b*min(x[0]*y[0], x[1]*y[1]) < a*labels[2]
    assert feasible(observations)
    print("One scaling fits all six paths of a mixed-parity subdivision of K4.")


if __name__ == "__main__":
    check_pinned()
    check_graphs()
