"""Construct both finite modulus-23 seeds as actual bit-packed sign matrices.

Run this file to test every pair of distinct rows of the two final matrices.
Bit j is one when column j has sign -1.
"""
from itertools import accumulate
from math import gcd


def negbits(values):
    return sum(1 << i for i, val in enumerate(values) if val < 0)


def repeat_signs(values, width):
    full = (1 << width) - 1
    return sum(full << (j*width) for j, val in enumerate(values) if val < 0)


def gs(masks, width, bordered=False):
    """Goethals--Seidel with optional four-row border of Egan et al., Theorem 5."""
    # Each triple gives the sign, generator index, and circulant mode:
    # A (0), AR (1), or A^t R (2), with R sending j to -j.
    blocks = (
        ((1,0,0),(1,1,1),(1,2,1),(1,3,1)),
        ((-1,1,1),(1,0,0),(1,3,2),(-1,2,2)),
        ((-1,2,1),(-1,3,2),(1,0,0),(1,1,2)),
        ((-1,3,1),(1,2,2),(-1,1,2),(1,0,0)),
    )
    top = ((1,1,1,1),(1,-1,1,-1),(1,-1,-1,1),(1,1,-1,-1))
    left = ((1,1,1,1),(-1,1,1,-1),(-1,-1,1,1),(-1,1,-1,1))
    full = (1 << width) - 1
    rev = [sum((mask >> (-i % width) & 1) << i for i in range(width)) for mask in masks]
    rows = []
    if bordered:
        for i in range(4):
            corner = (1 if i == j else -1 for j in range(4))
            rows.append(negbits(corner) | (repeat_signs(top[i], width) << 4))
    for i, group in enumerate(blocks):
        for t in range(width):
            row = 0
            for j, (sign, idx, mode) in enumerate(group):
                mask = rev[idx] if mode == 1 else masks[idx]
                shift = (t if mode == 0 else -t) % width
                word = (mask << shift & full) | (mask >> (width - shift))
                row |= (word if sign == 1 else word ^ full) << (width*j)
            rows.append((negbits(left[i]) | row << 4) if bordered else row)
    return rows


def seed_4412():
    n = 1102
    squares = {i*i % n for i in range(n) if gcd(i, n) == 1}
    remaining = set(range(1, n))
    orbits = []
    while remaining:
        rep = min(remaining)
        orbit = {u*rep % n for u in squares}
        orbits.append(sum(1 << x for x in orbit))
        remaining -= orbit
    masks = [sum(o for j, o in enumerate(orbits) if code >> j & 1)
             for code in (41123, 69846, 104906, 84825)]
    assert [(n - 2*m.bit_count()) % 23 for m in masks] == [2,0,0,0]
    for j in range(1, n):
        total = sum(n-2*(m ^ ((m >> j) | ((m << (n-j)) & ((1<<n)-1)))).bit_count()
                    for m in masks)
        assert (total + 4) % 23 == 0
    return gs(masks, n, bordered=True)


def modulus_23_order_74():
    residues = {pow(t, 4, 37) for t in range(1, 37)}
    assert len(residues) == 9
    assert all(sum((x+s) % 37 in residues for x in residues) == 2 for s in range(1, 37))
    first = [sum(1 << j for j in range(37) if (j-i) % 37 in residues) for i in range(37)]
    trans = [sum(1 << j for j in range(37) if (i-j) % 37 in residues) for i in range(37)]
    return first + [((1 << 37) - 1) | row << 37 for row in trans]


def double(rows):
    n = len(rows)
    full = (1 << n) - 1
    return [row | row << n for row in rows] + [row | (row ^ full) << n for row in rows]


def core(rows):
    full = (1 << len(rows)) - 1
    normal = [row ^ rows[0] for row in rows[1:]]
    return [(row ^ (full if row & 1 else 0)) >> 1 for row in normal]


def seed_4748():
    skew = gs((195594,311346,383418,235164), 19)
    for i in range(76):
        for j in range(76):
            assert ((skew[i] >> j) ^ (skew[j] >> i)) & 1 == (i != j)
            assert i != j or not (skew[i] >> j & 1)
    h28 = gs((112,66,36,36), 7)
    squares = {i*i % 59 for i in range(1,59)}
    # Paley I for 59 followed by ordinary doubling.
    h60 = [0] + [1 | sum(1 << (j+1) for j in range(59) if i != j and (j-i) % 59 not in squares)
                 for i in range(59)]
    h120 = double(h60)
    for mat in (skew,h28,h120):
        check_gram(mat)
    h74 = modulus_23_order_74()
    check_gram(h74, 23)
    parts = [core(h28)]*72 + [core(h120)]*3 + [core(h74)]
    widths = list(map(len, parts))
    assert sum(widths) == 2374 and all(u % 23 == 4 for u in widths)
    starts = list(accumulate([0] + widths))
    rows = []
    for i, part in enumerate(parts):
        other = sum(((1 << width)-1) << starts[j]
                    for j, width in enumerate(widths) if j != i and skew[i] >> j & 1)
        rows.extend(other | (row << starts[i]) for row in part)
    return double(rows)


def check_gram(rows, mod=0):
    n = len(rows)
    assert all(row >= 0 and row.bit_length() <= n for row in rows)
    for i, row in enumerate(rows):
        for j in range(i):
            gram = n - 2*(row ^ rows[j]).bit_count()
            assert (gram % mod if mod else gram) == 0, (i,j,gram)


if __name__ == '__main__':
    for make in (seed_4412, seed_4748):
        rows = make()
        check_gram(rows, 23)
        n = len(rows)
        print(f'order {n}: all {n*(n-1)//2} off-diagonal row products vanish modulo 23')
