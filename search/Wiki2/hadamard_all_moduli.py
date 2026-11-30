"""Exact square-order T-matrix and two-denominator Paley starter checks.

Uses untransformed octic classes in equation (36) of Xia et al. Checks all
differences of the original supplementary difference sets and every row
pair of the final ordinary Hadamard matrices. No third-party dependencies.
"""

from itertools import product
from math import gcd, isqrt


def field_tables(p):
    """Represent F_(p²) by (constant, linear coefficient) in a quadratic basis."""
    squares = {x * x % p for x in range(1, p)}
    nu = next(d for d in range(2, p) if d not in squares)
    points = list(product(range(p), repeat=2))

    def multiply(x, y):
        a, b = x
        c, d = y
        return (a * c + nu * b * d) % p, (a * d + b * c) % p

    def powers(x):
        out = [(1, 0)]
        y = x
        while y != (1, 0):
            out.append(y)
            y = multiply(y, x)
        return out

    generators = (powers(x) for x in points if x != (0, 0))
    primitive = next(table for table in generators if len(table) == p * p - 1)
    return points, multiply, primitive, squares


def xia_multiplier(q):
    points, _, primitive, _ = field_tables(q)
    zero = (0, 0)
    m = (q - 3) // 8
    assert q == 8 * m + 3
    period = 2 * (q + 1)
    half = q + 1
    lines = [set(primitive[i::period]) for i in range(period)]
    octics = [set(primitive[i::8]) for i in range(8)]

    def opposite(indices):
        return set().union(*(lines[j] | lines[(j + half) % period] for j in indices))

    # In the untransformed cyclotomic partition, the order-eight labels
    # may be changed by odd multiplication of their exponent (a new generator).
    def make_sets(class_labels):
        classes = [octics[j] for j in class_labels]
        first, remaining = [], []
        for j in class_labels[:4]:
            indices = list(range(j, period, 8))
            first.append(opposite(indices[:m]))
            remaining.append(opposite(indices[m:]))
        return (first[3] | classes[0] | classes[1] | classes[2],
                first[0] | remaining[1] | first[2] | classes[3],
                first[1] | classes[2] | classes[3] | classes[4],
                remaining[0] | first[2] | first[3] | classes[5])

    def valid(sets):
        if any(len(d) != q * (q - 1) // 2 for d in sets):
            return False
        for a, b in points:
            if (a, b) != zero:
                count = sum(((x + a) % q, (y + b) % q) in d for d in sets for x, y in d)
                if count != q * (q - 2):
                    return False
        return all(sum(x in d for d in sets) % 2 == 0 for x in points)

    sets = next(d for g in (1, 3, 5, 7)
                if valid(d := make_sets([g * j % 8 for j in range(8)])))
    data = {}
    for x in points:
        signs = [1 - 2 * (x in d) for d in sets]
        numerators = [sum((-1) ** ((i & j).bit_count()) * a for j, a in enumerate(signs))
                      for i in range(4)]
        assert all(t % 4 == 0 for t in numerators)
        cols = [t // 4 for t in numerators]
        assert sum(t * t for t in cols) == 1
        data[x] = cols
    for a, b in points:
        ac = sum(sum(t * v for t, v in zip(data[x, y], data[(x+a) % q, (y+b) % q]))
                 for x, y in points)
        assert ac == (q * q if (a, b) == zero else 0)
    return data


def paley_blocks(p, denominator):
    """Use equivariant representatives of the norm-one torus on P¹(F_p)."""
    _, multiply, primitive, squares = field_tables(p)
    b = (p + 1) // denominator
    assert b % 2 == 1 and b * denominator == p + 1
    orbit_step = primitive[(p * p - 1) // b % len(primitive)]

    def key(v):
        x, y = v
        return x * pow(y, -1, p) % p if y else p

    unseen = set(range(p + 1))
    orbits = []
    while unseen:
        i = min(unseen)
        v = (i, 1) if i != p else (1, 0)
        orbit = []
        for _ in range(b):
            unseen.remove(key(v))
            orbit.append(v)
            v = multiply(v, orbit_step)
        assert v == orbit[0]
        orbits.append(orbit)

    def char_det(v, w):
        det = (v[0] * w[1] - v[1] * w[0]) % p
        return 0 if det == 0 else (1 if det in squares else -1)

    def entry(i, t, j, s):
        v, w = orbits[i % denominator][t], orbits[j % denominator][s]
        c = char_det(v, w)
        one = int(key(v) == key(w))
        if denominator == 4:
            return c + one
        i, j = i // 2, j // 2
        if i == j == 1:
            return -c - one
        return c + one if i == j else c - one

    blocks = [[[entry(i, 0, j, s) for s in range(b)] for j in range(4)] for i in range(4)]
    assert all(entry(i, t, j, s) == blocks[i][j][(s-t) % b]
               for i, j, s, t in product(range(4), range(4), range(b), range(b)))
    return blocks


def starter_gram(q, p, denominator):
    tc, blocks = xia_multiplier(q), paley_blocks(p, denominator)
    b = (p + 1) // denominator
    group = list(product(range(q), range(q), range(b)))
    f = [[sum(tc[x,y][i] * blocks[i][j][t] for i in range(4)) for x,y,t in group]
         for j in range(4)]
    assert all(z in (-1, 1) for word in f for z in word)

    # The four columns of the following oriented Goethals–Seidel array.
    # Modes 0,1,2 evaluate respectively at y-x, -x-y, y+x.
    layout = (((0, 0, 1), (1, 1, 1), (2, 1, 1), (3, 1, 1)),
              ((1, 1, -1), (0, 0, 1), (3, 2, 1), (2, 2, -1)),
              ((2, 1, -1), (3, 2, -1), (0, 0, 1), (1, 2, 1)),
              ((3, 1, -1), (2, 2, 1), (1, 2, -1), (0, 0, 1)))
    masks = []
    n = 4 * len(group)
    for row in layout:
        for x0, x1, x2 in group:
            mask = 0
            for j, mode, sign in row:
                a = -1 if mode in (0, 1) else 1
                c = -1 if mode == 1 else 1
                for y0, y1, y2 in group:
                    index = (((a*x0+c*y0) % q)*q+(a*x1+c*y1) % q)*b + (a*x2+c*y2) % b
                    mask = (mask << 1) | int(f[j][index] == sign)
            assert all(2 * (mask ^ old).bit_count() == n for old in masks)
            masks.append(mask)
    print(f"q={q}, P={p}, e={denominator}, order {n}, {len(masks)*(n-1)//2} integer row dots")


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def check_progressions():
    modulus = 8 * 3 * 5 * 7 * 11 * 13
    for z in (93, 95, 399, 475, 1001):
        e = 4 if 2*z % 3 == 1 else 2
        q = next(q for q in range(3, 10000, 8) if prime(q) and
                 gcd(q * (e*z-q*q), modulus) == 1)
        r = (e*z * pow(q*q, -1, e*modulus) - 1) % (e*modulus)
        p = next(r + h*e*modulus for h in range(100) if prime(r + h*e*modulus))
        assert p % (2*e) == e - 1 and ((p+1)//e*q*q - z) % modulus == 0
        print(f"odd quarter-order class {z} mod {modulus}, e={e}, q={q}, P={p}")


if __name__ == "__main__":
    for example in ((3, 11, 4), (3, 13, 2), (11, 11, 4)):
        starter_gram(*example)
    check_progressions()
