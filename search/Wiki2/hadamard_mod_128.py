"""Replay the modulus-128 finite reduction. Run with standard Python 3.

Input data are positive real existence results from the cited censuses and cyclic
sign masks. Every stored modular autocorrelation is checked at every shift.
"""

import hadamard_mod_128_joined as joined
from functools import cache
from math import gcd


# Each row of Egan et al., Table 5, is a coefficient times a prime.
TABLE_FIVE = {
    4: (599, 643, 719, 739, 751, 839, 859, 863, 907, 947, 971, 1019, 1031, 1039, 1051, 1087, 1103, 1187, 1223, 1259, 1283, 1291, 1319, 1327, 1367, 1423, 1427, 1439, 1451, 1471, 1487, 1499, 1543, 1559, 1567, 1571, 1579, 1583, 1619, 1663, 1667, 1699, 1747, 1783, 1787, 1831, 1847, 1871, 1879, 1907, 1979, 1987, 2027, 2039, 2063, 2083, 2087, 2099, 2203, 2207, 2251, 2287, 2339, 2347, 2371, 2383, 2399, 2423, 2459),
    12: (223, 419, 479, 491, 571, 631, 643),
    20: (191, 223, 359, 419, 443, 463),
    28: (167, 283, 347),
    36: (191,),
    44: (179,),
    52: (167, 179),
    8: (599, 719, 739, 839, 1031, 1087),
}
NOVEMBER_REAL = {2572, 3356, 3436, 3820, 4204, 5912, 6712, 6796, 8248, 8696}

# (order, border width, multiplier exponent, four sign masks).
# For width four, the first sequence carries the exceptional row sum.
QUADRUPLES = [
    (2396, 0, 2, (0, 0, 3, 2)),
    (2676, 0, 2, (57, 130, 181, 151)),
    (2956, 0, 1, (0, 1, 1, 1)),
    (3004, 0, 10, (94, 217, 943, 747)),
    (3628, 0, 6, (48, 45, 49, 33)),
    (3884, 0, 10, (2, 16, 534, 557)),
    (4124, 0, 2, (2, 2, 3, 2)),
    (4460, 4, 4, (170, 299, 361, 357)),
    (4676, 0, 2, (0, 152, 151, 134)),
    (4748, 0, 1, (0, 1, 1, 1)),
    (4792, 0, 2, (0, 11, 21, 18)),
    (5028, 0, 2, (0, 177, 161, 161)),
    (5132, 0, 1, (0, 1, 1, 1)),
    (5164, 0, 6, (24, 30, 35, 18)),
    (5308, 0, 2, (2, 3, 3, 3)),
    (5468, 0, 2, (0, 0, 3, 2)),
    (5692, 0, 6, (4, 60, 59, 61)),
    (5748, 0, 2, (39, 132, 171, 182)),
    (5804, 0, 2, (0, 0, 2, 0)),
    (5884, 0, 10, (37, 891, 904, 632)),
    (5892, 0, 1, (0, 0, 7, 0)),
    (6172, 0, 2, (2, 2, 3, 2)),
    (6284, 0, 1, (0, 1, 1, 1)),
    (6316, 0, 2, (0, 0, 2, 0)),
    (6332, 0, 2, (2, 3, 3, 3)),
    (6668, 0, 1, (0, 1, 1, 1)),
    (6852, 0, 2, (0, 32, 33, 33)),
    (6988, 0, 6, (48, 28, 49, 29)),
    (7180, 0, 1, (0, 7, 7, 7)),
    (7324, 0, 3, (3, 6, 5, 7)),
    (7484, 0, 10, (592, 961, 578, 274)),
    (7516, 0, 2, (0, 0, 3, 2)),
    (7572, 0, 2, (34, 137, 162, 191)),
    (7716, 0, 2, (136, 137, 179, 151)),
    (7876, 0, 2, (0, 33, 226, 192)),
    (7924, 0, 2, (0, 48, 237, 207)),
    (7948, 0, 1, (0, 1, 1, 1)),
    (8332, 0, 1, (0, 1, 1, 1)),
    (8380, 0, 2, (6, 46, 185, 110)),
    (8396, 4, 4, (210, 472, 342, 279)),
    (8812, 0, 6, (0, 58, 57, 38)),
    (8860, 0, 2, (16, 50, 243, 241)),
    (9004, 0, 6, (2, 16, 63, 32)),
    (9260, 0, 2, (20, 38, 255, 23)),
    (9308, 0, 2, (0, 56, 178, 86)),
    (9356, 0, 1, (0, 1, 1, 1)),
    (9388, 0, 2, (0, 0, 2, 0)),
    (9484, 0, 1, (0, 1, 1, 1)),
    (9716, 0, 2, (0, 8, 150, 32)),
    (9836, 4, 4, (184, 309, 348, 405)),
    (3788, 4, 2, (38139, 89381, 88560, 71525)),
    (4156, 4, 2, (72372, 115619, 79513, 79507)),
    (5996, 4, 2, (33860, 46827, 75841, 47711)),
]

# (target residue, block length, multiplier exponent, sign mask).
EXTENSIONS = [
    (44, 129, 2, 113),
    (36, 1793, 2, 101),
    (12, 1793, 2, 105),
    (8, 2177, 2, 120),
    (56, 2177, 2, 114),
    (80, 3713, 2, 51),
    (48, 3713, 2, 58),
    (24, 3841, 2, 101),
    (40, 3841, 2, 105),
    (28, 5377, 2, 101),
    (20, 5377, 2, 105),
    (32, 6913, 2, 102),
    (96, 6913, 2, 106),
    (68, 7169, 2, 58),
    (108, 7169, 2, 57),
]


@cache
def multiplier_orbits(length, exponent):
    units = {pow(i, exponent, length) for i in range(length) if gcd(i, length) == 1}
    left = set(range(1, length))
    result = []
    while left:
        rep = min(left)
        orbit = {rep * u % length for u in units}
        result.append(sum(1 << x for x in orbit))
        left.difference_update(orbit)
    return result


def negatives(length, exponent, code):
    orbits = multiplier_orbits(length, exponent)
    assert 0 <= code < 2**len(orbits)
    return sum(orbit for j, orbit in enumerate(orbits) if code & (1 << j))


def correlation(mask, length, shift):
    bits = (1 << length) - 1
    rotation = (mask >> shift) | ((mask << (length - shift)) & bits)
    return length - 2 * (rotation ^ mask).bit_count()


def check_border(row_sums):
    """Compute every scalar entry in the interior/border cross product."""
    from itertools import product
    corner = [[1 if i == j else -1 for j in range(4)] for i in range(4)]
    top = [[1,1,1,1], [1,-1,1,-1], [1,-1,-1,1], [1,1,-1,-1]]
    left = [[1,1,1,1], [-1,1,1,-1], [-1,-1,1,1], [-1,1,-1,1]]
    for signs in product((-1, 1), repeat=4):
        a, b, c, d = [s*t for s, t in zip(signs, row_sums)]
        core = [[a,b,c,d], [-b,a,d,-c], [-c,-d,a,b], [-d,c,-b,a]]
        if all(sum(left[i][k]*corner[j][k] + core[i][k]*top[j][k] for k in range(4))
               % 128 == 0 for i in range(4) for j in range(4)):
            return True
    return False


def check_product_group_6876():
    """Check all shifts of four sign sequences on C3 x C3 x C191."""
    length = 191
    bits = (1 << length) - 1
    squares = {i*i % length for i in range(1, length)}
    classes = [0 if c == 0 else (1 if c in squares else 2) for c in range(length)]
    words = []
    for mask in (3, 181, 1095, 1067):
        slabs = {}
        for a in range(3):
            for b in range(3):
                offset = 6*int(a != 0) + 3*int(b != 0)
                slabs[a,b] = sum(1 << c for c, j in enumerate(classes)
                                 if offset+j and mask & (1 << (offset+j-1)))
        words.append(slabs)
    for x in range(3):
        for y in range(3):
            for z in range(length):
                mismatches = 0
                for slabs in words:
                    for (a,b), slab in slabs.items():
                        other = slabs[(a+x) % 3, (b+y) % 3]
                        translated = (other >> z) | (other << (length-z) & bits)
                        mismatches += (slab ^ translated).bit_count()
                gram = 6876 - 2*mismatches
                assert gram % 128 == (6876 if (x,y,z) == (0,0,0) else 0) % 128
    return 6876


def verified_seeds():
    sizes = set()
    for order, border, exponent, codes in QUADRUPLES:
        length = (order - border) // 4
        assert order == 4*length + border and border in (0, 4)
        masks = [negatives(length, exponent, x) for x in codes]
        assert all((sum(correlation(x, length, s) for x in masks) + border) % 128 == 0
                   for s in range(1, length)), order
        if border:
            assert check_border([length - 2*x.bit_count() for x in masks]), order
        sizes.add(order)
    return sizes


def verified_steps():
    steps = {}
    for residue, length, exponent, code in EXTENSIONS:
        mask = negatives(length, exponent, code)
        assert length % 128 == 1
        assert (length - 2*mask.bit_count()) % 128 in (1, 127)
        assert all((correlation(mask, length, s) - 1 + residue) % 128 == 0
                   for s in range(1, length))
        steps[residue] = length - 1
    return steps


def check_modulus_64(ordinary_exceptions, verified_orders):
    """The same induction at 64 needs just three modular seeds beyond the census."""
    bases = set()
    for residue in range(4, 64, 4):
        if residue in (4, 8, 16):
            continue
        r = residue - 1
        step = pow(r, -1, 64) * r - 1
        assert step > 0 and step % 64 == 0
        bases.update(range(residue, step + 1, 64))
    assert len(bases) == 184 and max(bases) == 3004
    gaps = bases & (ordinary_exceptions - NOVEMBER_REAL)
    assert gaps == {2676, 2876, 3004} and gaps <= verified_orders


def check():
    ordinary_exceptions = {k*p for k, ps in TABLE_FIVE.items() for p in ps}
    assert len(ordinary_exceptions) == 95 and NOVEMBER_REAL <= ordinary_exceptions
    seeds = verified_seeds()
    joined_seeds = joined.CERTIFICATES.keys() | joined.DUAL_GROUPS.keys()
    for n in joined_seeds:
        joined.verify(n)
    extra_seeds = joined_seeds | {check_product_group_6876()}
    check_modulus_64(ordinary_exceptions, seeds | extra_seeds)
    steps = verified_steps()
    known = set()
    limit = 20000
    for n in range(4, limit+1, 4):
        residue = n % 128
        r = (n-1) % 128
        b = 1 + pow(r, -1, 128)
        d = (b-1)*r - 1
        # b-1 short ordinary cores of sizes r or r+128; the last comes from n-d-128j.
        if (n <= 10000 and (n not in ordinary_exceptions or n in NOVEMBER_REAL)
                or n in seeds or n in extra_seeds or residue in (0, 4, 8, 16)
                or n % 8 == 0 and n//2 in known
                or residue in steps and n-steps[residue] in known
                or any(n-d-128*j in known for j in range(b))):
            known.add(n)
    missing = sorted(set(range(4, limit+1, 4)) - known)
    # Beyond the verified interval all-short cores give a smaller positive
    # order in the same residue; the zero residue uses the all-ones matrix.
    for residue in range(4, 128, 4):
        r = residue-1
        b = 1 + pow(r, -1, 128)
        d = (b-1)*r - 1
        assert 0 < d <= limit-max(missing, default=0) and d % 128 == 0
    print(f'{len(seeds)} cyclic quadruples, one product-group quadruple, {len(joined_seeds)} joined arrays; {len(steps)} cyclic steps.')
    print(f'{len(missing)} uncovered orders: {missing}')
    assert not missing


if __name__ == '__main__':
    check()
