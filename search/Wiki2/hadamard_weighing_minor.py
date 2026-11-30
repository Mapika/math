"""Replay a sparse weighing-minor expansion, its repetition, and the 3,5,7 cover."""

from math import gcd


def paley_twelve():
    squares = {i * i % 11 for i in range(1, 11)}
    return [[1] * 12] + [
        [1] + [1 if (j - i) % 11 in squares else -1 for j in range(11)]
        for i in range(11)
    ]


def gram_check(matrix, modulus):
    """Count disagreements by bit operations and recover every integral row dot."""
    n = len(matrix)
    assert all(len(row) == n and set(row) <= {-1, 1} for row in matrix)
    masks = [sum(1 << j for j, entry in enumerate(row) if entry == 1) for row in matrix]
    for i, x in enumerate(masks):
        for y in masks[:i]:
            dot = n - 2 * (x ^ y).bit_count()
            assert (dot % modulus if modulus else dot) == 0


def expanded(matrix, rows, cols, weight, modulus):
    """Duplicate marked rows and columns; keep the original ordering of centers."""
    def indices(marked):
        mark_id = {a: i for i, a in enumerate(marked)}
        return [(a, mark_id.get(a), phase) for a in range(len(matrix))
                for phase in range(modulus + 1 if a in mark_id else 1)]

    ri, ci = indices(rows), indices(cols)
    new = [[-matrix[a][b] if i is not None and j is not None and
            weight[i][j] and x != y else matrix[a][b] for b, j, y in ci]
           for a, i, x in ri]
    new_rows = [ri.index((a, i, 0)) for i, a in enumerate(rows)]
    new_cols = [ci.index((b, j, 0)) for j, b in enumerate(cols)]
    assert all(matrix[a][b] == new[aa][bb] for a, aa in zip(rows, new_rows)
               for b, bb in zip(cols, new_cols))
    return new, new_rows, new_cols


def main():
    weight = [(1, 1, 1, 0), (1, -1, 0, 1), (1, 0, -1, -1), (0, 1, -1, 1)]
    assert all(sum(x * y for x, y in zip(a, b)) == (3 if i == j else 0)
               for i, a in enumerate(weight) for j, b in enumerate(weight))
    matrix = paley_twelve()
    gram_check(matrix, 0)
    rows, cols = [0, 1, 2, 3], [0, 1, 2, 4]
    assert all(w in (0, matrix[rows[i]][cols[j]]) for i, row in enumerate(weight)
               for j, w in enumerate(row))
    for expected in (108, 204):
        matrix, rows, cols = expanded(matrix, rows, cols, weight, 24)
        assert len(matrix) == expected
        gram_check(matrix, 24)
        print(f"modulus 24, order {expected}, checked {expected * (expected - 1) // 2} row pairs")

    lengths = (1, 11, 13, 17, 19, 23)
    assert all(gcd(u, 105) == 1 for u in lengths)
    for k in range(105):
        assert any(gcd(2 * k - u, 105) == 1 for u in lengths)
    assert gcd(2 * 93 - 13, 105) == 1
    print("all 105 quarter-order classes covered; u=13 works at k=93")


if __name__ == "__main__":
    main()
