"""Reconstruct the order-106, 142 and 178 sign matrices and their integer Grams."""

from collections import Counter
from itertools import combinations

BLOCKS = (15, 15, 15, 16, 16, 16, 16)
BLOCK_SIGNS = (
    "+-+--++",
    "-++++--",
    "++-----",
    "+----+-",
    "+-----+",
    "-+--+--",
    "-+-+---",
)


def dot_distribution(rows, n):
    assert len(rows) == n and all(0 <= r < 1 << n for r in rows)
    return Counter(n - 2 * (a ^ b).bit_count() for a, b in combinations(rows, 2))


def design109():
    index = [(group, a) for group, size in enumerate(BLOCKS) for a in range(size)]
    difference_set = {1, 3, 6, 7, 9, 10, 11}
    assert sum(1 << a for a in difference_set) == 3786

    def negative(i, a, j, b):
        flip = BLOCK_SIGNS[i][j] == "-"
        if i != j:
            return flip
        if i < 3:
            return flip ^ ((a-b) % 15 in difference_set)
        return flip ^ (a // 4 == b // 4) ^ (a % 4 == b % 4)

    return [sum(negative(i, a, j, b) << k for k, (j, b) in enumerate(index))
            for i, a in index]


def design69():
    def column(i, j):
        return 4 + i*13 + j % 13

    rows = [list(range(4)) + [column(i, j) for j in range(13)] for i in range(4)]
    starters = ((1, 3, 9), (2, 5, 6), (4, 10, 12), (7, 8, 11))
    for r in range(4):
        for t in range(13):
            rows.append([r] + [column((r+i) % 4, j+t)
                                for i, group in enumerate(starters) for j in group]
                        + [column(4, j+t) for j in (0, 4, 10, 12)])
    for t in range(13):
        rows.append([column(i, j+t) for i in range(4) for j in (0, 1, 3, 9)] + [column(4, t)])
    return [sum(1 << j for j in row) for row in rows]


def johnson(d):
    edges = [frozenset()] + [frozenset(pair) for pair in combinations(range(d), 2)]
    return [sum((len(a & b) % 2) << j for j, b in enumerate(edges)) for a in edges]


def period71():
    q = 71
    supports = (0x28640130AC28021E2, 0x4404064921611EC55C)

    def sign(mask, j):
        return bool(mask >> (j % q) & 1)

    a, b = supports
    pairs = []
    for i in range(q):
        pairs.append(([sign(a, j-i) for j in range(q)], [sign(b, j-i) for j in range(q)]))
    for i in range(q):
        pairs.append(([not sign(b, i-j) for j in range(q)], [sign(a, i-j) for j in range(q)]))
    return [sum(x << j for j, x in enumerate(left + right)) for left, right in pairs]


def main():
    block = design109()
    assert Counter(109-2*r.bit_count() for r in block) == {-35: 79, 1: 30}
    assert dot_distribution(block, 109) == {-51: 1185, -15: 1474, 21: 2432, 93: 795}
    core = design69()
    for n, rows in [(70, core + [0]), (106, johnson(15)), (142, period71()),
                    (178, core + [r << 69 for r in block])]:
        gram = dot_distribution(rows, n)
        assert all(x % 18 == 0 for x in gram)
        print(f"{n} rows, off-diagonal integer products {dict(sorted(gram.items()))}")


if __name__ == "__main__":
    main()
