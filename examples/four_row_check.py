"""Check finite four-row examples and compare the earlier small-mask criteria.

Run with uv run --no-project --with z3-solver python examples/four_row_check.py
"""

from itertools import combinations, product

from z3 import Real, SolverFor, sat, unsat

from anchored_pairs import EDGES, attainable_arc_sets, contains_obstruction, orientations
from positive_completion import predicted_bad


def feasibility(columns, require_nonnegative):
    """Encode rank <= 2 directly by vanishing of every three-by-three minor."""
    solver = SolverFor("QF_NRA")
    solver.set(timeout=30000)
    values = []
    for j, column in enumerate(columns):
        entries = []
        for i, observed in enumerate(column):
            if observed is None:
                value = Real(f"x_{i}_{j}")
                if require_nonnegative:
                    solver.add(value >= 0)
            else:
                assert observed > 0
                value = observed
            entries.append(value)
        values.append(entries)
    for i, j, k in combinations(range(4), 3):
        for p, q, r in combinations(range(len(columns)), 3):
            a, b, c = (values[t][i] for t in (p, q, r))
            d, e, f = (values[t][j] for t in (p, q, r))
            g, h, l = (values[t][k] for t in (p, q, r))
            solver.add(a*(e*l-f*h) - b*(d*l-f*g) + c*(d*h-e*g) == 0)
    return solver.check()


def check_witnesses():
    full = (1, 1, 1, 1)
    examples = {
        "two full columns and a pair": [full, (1, 2, 3, 4), (5, 3, None, None)],
        "two full columns and a triple": [full, (1, 2, 3, 4), (5, 3, 1, None)],
        "one triple and an internal pair": [full, (1, 2, 3, None), (3, 1, None, None)],
        "distinct triples with a full column": [full, (5, 3, 1, None), (1, 2, None, 4)],
        "repeated triple and outside pair": [full, (1, 2, 3, None), (3, 2, 1, None),
                                              (None, 1, None, 4)],
        "mixed triples without full column": [(2, 1, 1, None), (3, 2, 1, None),
                                               (1, 3, None, 1)],
        "four distinct triples": [(None, 1, 1, 1), (1, None, 2, 3),
                                  (1, 1, None, 1), (3, 2, 1, None)],
        "three-row obstruction lifted through two distinct triples": [
            (1, 1, 1, None), (1, 3, None, 1), (3, 1, None, None),
            (1, None, 3, 1), (3, None, 1, None), (None, 1, 3, None), (None, 3, 1, None),
        ],
    }
    for label, columns in examples.items():
        assert feasibility(columns, False) == sat, label
        assert feasibility(columns, True) == unsat, label
    # Several observations touch the new row, including reversals on a pair.
    extensions = [(1, 2, 3, None), (3, 2, 1, None), (1, None, None, 100),
                  (100, None, None, 1), (None, 3, None, 1), (None, None, 7, 2)]
    assert feasibility(extensions, True) == sat
    print(f"{len(examples)} signed-only examples and one feasible row-extension example verified.")


def check_specializations():
    feasible = attainable_arc_sets()
    masks = 0
    for counts in product(range(3), repeat=len(EDGES)):
        assert contains_obstruction(counts) == any(d not in feasible for d in orientations(counts))
        masks += 1
    # Check the rule for no full column and common triple support 123 against
    # the three-row theorem, also varying multiplicities on all outside pairs.
    comparisons = 0
    inside_pairs = ((0, 1), (0, 2), (1, 2))
    for count_triples in range(3):
        for counts in product(range(3), repeat=len(EDGES)):
            multiplicity = dict(zip(EDGES, counts))
            internal = [multiplicity[pair] for pair in inside_pairs]
            bad = ((count_triples == 1 and all(n == 2 for n in internal)) or
                   (count_triples == 2 and any(internal)))
            projected = [7] * count_triples
            for (i, j), count in multiplicity.items():
                projected.extend([((1 << i) | (1 << j)) & 7] * count)
            assert predicted_bad(projected) == bad
            comparisons += 1
    print(f"{masks} anchored pair masks agree with exact affine feasibility.")
    print(f"{comparisons} common-support masks agree with the three-row theorem.")


if __name__ == "__main__":
    check_witnesses()
    check_specializations()
