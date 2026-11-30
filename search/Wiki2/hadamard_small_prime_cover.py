"""Finite inductive certificates for MH(n, ell), for every positive n divisible by four.

Run with Python 3. Optional --details prints one progression step per residue
and the exceptional seeds used in the finite part of the proof.
"""
import argparse
from functools import cache
from math import isqrt, lcm

from hadamard_small_prime_cover_matrices import check_gram, seed_4412, seed_4748

# Egan et al., Table 5, restricted to n <= 4784. Only the positive census
# assertions are used. Kishan's separate real matrices give five extra seeds.
CENSUS_LIMIT = 4784
SURVEY_EXCEPTIONS = {
    2396, 2572, 2676, 2876, 2956, 3004, 3356, 3436, 3452,
    3628, 3788, 3820, 3884, 4076, 4124, 4156, 4204, 4348, 4412,
    4460, 4676, 4748,
}
ADDITIONAL_REAL = {2572, 3356, 3436, 3820, 4204}


@cache
def prime_power(n):
    if n < 2:
        return False
    p = next((d for d in range(2, isqrt(n) + 1) if n % d == 0), n)
    while n % p == 0:
        n //= p
    return n == 1


def ordinary(n):
    return n in (1, 2) or (
        n % 4 == 0 and (n in ADDITIONAL_REAL
                        or (n <= CENSUS_LIMIT and n not in SURVEY_EXCEPTIONS)
                        or prime_power(n - 1) or prime_power(n // 2 - 1))
    )


def check_skew_36():
    """Goethals--Seidel array: check every entry, skew identity and Gram entry."""
    masks = (30, 494, 474, 428)
    blocks = (
        ((1,0,0),(1,1,1),(1,2,1),(1,3,1)),
        ((-1,1,1),(1,0,0),(-1,3,2),(1,2,2)),
        ((-1,2,1),(1,3,2),(1,0,0),(-1,1,2)),
        ((-1,3,1),(-1,2,2),(1,1,2),(1,0,0)),
    )
    def entry(i, j):
        sign, idx, mode = blocks[i // 9][j // 9]
        t, s = i % 9, j % 9
        pos = (s-t, -t-s, t+s)[mode] % 9
        return sign * (-1 if masks[idx] & (1 << pos) else 1)
    mat = [[entry(i, j) for j in range(36)] for i in range(36)]
    for i in range(36):
        for j in range(36):
            assert mat[i][j] + mat[j][i] == 2 * (i == j)
            assert sum(a*b for a, b in zip(mat[i], mat[j])) == 36 * (i == j)


@cache
def skew(n):
    return (n in (2, 36) or (n % 4 == 0 and prime_power(n-1))
            or (n > 2 and n % 2 == 0 and skew(n//2)))


def progression_steps(mod):
    # An item [d, description] means MH(n,mod) implies MH(n+d,mod)
    # for every positive n in the residue, including intermediate nonmultiples of 4.
    steps = {r: {} for r in range(mod)}
    for p in range(3, 8 * mod**2, 4):
        if not (skew(p+1) or (mod == 23 and p+1 in (52, 76))):
            continue
        for q in range(1, 4*mod+1, 2):
            if ordinary(q+1) and (p*q) % mod == 1:
                steps[(q+1) % mod][p*q-1] = f'skew-core p={p}, q={q}'
    for t in range(4, 4*mod+1, 4):
        if ordinary(t) and t % mod in (1, mod-1):
            steps[1][t*t-1] = f'regular square t={t}'
    for q in range(2, 128):
        if not prime_power(q):
            continue
        degree, v, k, lam = 2, q*q+q+1, q+1, 1
        while v-1 <= 20000:
            if v % mod == 1 and k % mod in (0, 1):
                steps[(4*(k-lam)) % mod][v-1] = f'PG({degree},{q})'
            degree, v, k, lam = degree+1, q*v+1, v, k
    return steps


def verify(mod, details):
    direct = {r % mod for r in (0, 4, 8, 16)}
    steps = progression_steps(mod)
    periods = {}
    for r in range(mod):
        if r not in direct:
            d = min(steps[r], key=lambda d: lcm(4, d))
            periods[r] = lcm(4, d)
            if details:
                print(f'  r={r:2}, period={periods[r]:4}, {steps[r][d]}')
    limit = max(periods.values())
    extra = set()
    if mod == 23:
        for construct in (seed_4412, seed_4748):
            rows = construct()
            check_gram(rows, mod)
            extra.add(len(rows))
    proved = [False] * (limit + 1)
    for n in range(1, limit+1):
        r = n % mod
        proved[n] = (ordinary(n) or n in extra or r in (0, 4) or
                     any(proved[d] and proved[n//d] for d in range(2, isqrt(n)+1)
                         if n % d == 0) or
                     any(proved[n-d] for d in steps[r] if n > d))
    required = [n for n in range(4, limit+1, 4) if n <= periods.get(n % mod, 0)]
    missing = [n for n in required if not proved[n]]
    print(f'ell={mod}, max period={limit}, base orders={len(required)}, missing={missing}')
    if details:
        print('  base orders above the unconditional initial census:',
              [n for n in required if n >= 2396])
    assert not missing


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--details', action='store_true')
    args = parser.parse_args()
    check_skew_36()
    for ell in (11, 13, 17, 19, 23):
        verify(ell, args.details)
