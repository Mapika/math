"""Rebuild the exceptional 18-modular seeds and apply the modulus-36 construction."""
from itertools import product


def two_block_rows(group, add, subtract, index, negative_a, negative_b):
    """Build signed rows with the two circulant and two reversed blocks."""
    def a(x):
        return -1 if index(x) in negative_a else 1

    def b(x):
        return -1 if index(x) in negative_b else 1

    first = [[a(add(y, x)) for y in group] + [b(subtract(x, y)) for y in group]
             for x in group]
    second = [[-b(subtract(x, y)) for y in group] + [a(add(y, x)) for y in group]
              for x in group]
    return first + second


def gram_check(rows, diagonal, off_diagonal, modulus=None):
    assert all(len(row) == len(rows) and set(row) <= {-1, 1} for row in rows)
    for i, row in enumerate(rows):
        for j in range(i + 1):
            dot = sum(a * b for a, b in zip(row, rows[j]))
            expected = diagonal if i == j else off_diagonal
            if modulus is None:
                assert dot == expected, (i, j, dot)
            else:
                assert (dot - expected) % modulus == 0, (i, j, dot)


def extend(seed, block):
    """Normalize the seed, remove its first row and column, and join the cores."""
    size = len(seed)
    core = [[seed[0][0] * seed[i][0] * seed[0][j] * seed[i][j]
             for j in range(1, size)] for i in range(1, size)]
    return ([row + [1] * len(block) for row in core]
            + [[1] * (size - 1) + row for row in block])


def double(rows):
    return ([row + row for row in rows]
            + [row + [-v for v in row] for row in rows])


def main():
    plane = list(product(range(5), repeat=2))
    first_seed = two_block_rows(
        plane,
        lambda x, y: ((x[0] + y[0]) % 5, (x[1] + y[1]) % 5),
        lambda x, y: ((x[0] - y[0]) % 5, (x[1] - y[1]) % 5),
        lambda x: x[0] + 5 * x[1], {0, 1, 2, 5, 7, 11, 18}, {0, 12, 22},
    )
    gram_check(first_seed, 50, 0, 18)

    cyclic = range(43)
    # The negative sets are unions of orbits of multiplication by six.
    def orbit_union(starts):
        result = set()
        for x in starts:
            while x not in result:
                result.add(x)
                x = 6 * x % 43
        return result

    representatives = (1, 2, 3, 4, 5, 7, 9, 10, 13, 14, 19, 20, 21, 26)

    def support(code):
        return orbit_union(r for i, r in enumerate(representatives) if code >> i & 1)

    second_seed = two_block_rows(
        cyclic, lambda x, y: (x + y) % 43, lambda x, y: (x - y) % 43,
        lambda x: x, support(6259), support(8190),
    )
    gram_check(second_seed, 86, 0, 18)

    # Trace-zero lines of F_512 over F_8, in the cyclic Singer indexing.
    negative = {17, 33, 34, 45, 53, 59, 63, 66, 68}
    assert all(len(negative & {(x + s) % 73 for x in negative}) == 1
               for s in range(1, 73))
    block = [[-1 if (j - i) % 73 in negative else 1 for j in range(73)]
             for i in range(73)]
    assert all(sum(row) == 55 for row in block)
    gram_check(block, 73, 41)
    for seed in (first_seed, second_seed):
        half = extend(seed, block)
        assert len(half) == len(seed) + 72
        gram_check(half, len(half), 0, 18)
        full = double(half)
        gram_check(full, len(full), 0, 36)
    print("Orders 50 and 86 satisfy the complete Gram identities modulo 18.")
    print("The order-73 block extends them to 122 and 158 modulo 18.")
    print("Doubling gives full Gram identities modulo 36 at orders 244 and 316.")


if __name__ == "__main__":
    main()
