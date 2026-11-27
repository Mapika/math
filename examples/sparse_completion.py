"""Exact witness, degree and error-bound checks for sparse rank-two completion."""

from collections import Counter, defaultdict
from fractions import Fraction
from graphlib import CycleError, TopologicalSorter
from itertools import combinations, product


def coloring_parameters(vertices, arcs):
    for colors in product(range(2), repeat=vertices):
        induced = {v: [] for v in range(vertices)}
        for tail, head in arcs:
            if colors[tail] == colors[head]:
                induced[tail].append(head)
        try:
            reverse_order = tuple(TopologicalSorter(induced).static_order())
        except CycleError:
            continue
        heights = {}
        for v in reverse_order:
            heights[v] = 1 + max((heights[w] for w in induced[v]), default=0)
        low = [Fraction(1, 5 ** heights[v]) for v in range(vertices)]
        return [1 - t if color else t for t, color in zip(low, colors)]
    return None


def check_factorization(arcs, parameters, positive):
    row_parameters = []
    columns = []

    def add_row(t):
        row_parameters.append(t)
        return len(row_parameters) - 1

    def interpolate(i, u, j, v):
        slope = Fraction(v - u) / (row_parameters[j] - row_parameters[i])
        return u - slope * row_parameters[i], slope

    incidences = defaultdict(list)
    for tail, head in arcs:
        i, j = add_row(parameters[tail]), add_row(parameters[head])
        incidences[tail].append(i)
        incidences[head].append(j)
        columns.append(({i: 1, j: 3}, interpolate(i, 1, j, 3)))
    for rows in incidences.values():
        for i, j in zip(rows, rows[1:]):
            endpoint = Fraction(int(row_parameters[i] < Fraction(1, 2)))
            z = add_row(endpoint)
            columns.append(({i: 3, j: 3, z: 1}, interpolate(i, 3, z, 1)))

    if not arcs:
        # A fixed yes-instance also covers graphs with only isolated vertices.
        i, j = add_row(Fraction(0)), add_row(Fraction(1))
        columns.extend((({i: 1, j: 1}, (1, 0)), ({i: 1, j: 3}, (1, 2))))
    else:
        frames = [(add_row(Fraction(0)), add_row(Fraction(1)))
                  for _ in range(len(row_parameters))]
        for k, (a, b) in enumerate(frames):
            columns.extend((({a: 1, b: 1, k: 1}, (1, 0)), ({a: 1, b: 3}, (1, 2))))
            if k + 1 < len(frames):
                for successor in frames[k + 1]:
                    columns.append(({a: 1, b: 1, successor: 1}, (1, 0)))

    counts = Counter()
    for observed, (intercept, slope) in columns:
        assert 1 < len(observed) <= 3 and set(observed.values()) <= {1, 3}
        counts.update(observed.keys())
        for row, value in observed.items():
            assert intercept + slope * row_parameters[row] == value
        if positive:
            assert min(intercept, intercept + slope) > 0
    assert all(0 <= t <= 1 for t in row_parameters)
    assert len(counts) == len(row_parameters) and max(counts.values()) <= 5


def check_graph(vertices, arcs):
    check_factorization(arcs, [Fraction(v + 1, vertices + 1) for v in range(vertices)], False)
    parameters = coloring_parameters(vertices, arcs)
    if parameters is not None:
        check_factorization(arcs, parameters, True)
    return parameters is not None


def check_error_bounds():
    """Replay the rational estimates for one edge of the error-gap reduction."""
    error = Fraction(1, 100)
    inverse_norm = Fraction(1, 2) / (1 - error)
    frame_bound = Fraction(21, 1000)
    local_column_bound = Fraction(32, 1000)
    coefficient_bound = Fraction(3, 160)
    assert 4 * error * inverse_norm < frame_bound
    assert (error + frame_bound) / (1 - frame_bound) < local_column_bound
    assert inverse_norm * (local_column_bound + error / 2) < coefficient_bound

    central_coefficient = Fraction(1, 4)
    local_ratio = (central_coefficient + coefficient_bound) / (
        central_coefficient - coefficient_bound
    )
    assert local_ratio < Fraction(7, 6)
    monotone_ratio_bound = 2 * (1 + error) / (1 - error) * Fraction(7, 6)
    required_ratio = (3 - error) / (1 + error)
    assert monotone_ratio_bound < required_ratio


def main():
    pairs = tuple(combinations(range(4), 2))
    for directions in product(range(3), repeat=len(pairs)):
        arcs = [pair if d == 1 else pair[::-1] for pair, d in zip(pairs, directions) if d]
        assert check_graph(4, arcs)
    assert not check_graph(7, [(i, (i + step) % 7) for i in range(7) for step in (1, 2, 4)])
    assert not check_graph(3, [(i, j) for i in range(3) for j in range(3) if i != j])
    check_error_bounds()
    print('729 oriented four-vertex graphs: exact positive and signed witnesses; '
          'two non-two-colorable graphs: exact signed witnesses. '
          'Degree bounds and rational error-gap estimates pass.')


if __name__ == '__main__':
    main()
