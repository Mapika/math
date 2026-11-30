"""Search for the explicit seed matrices of the modulus-23 Hadamard induction.

The method and the code are those of `hadamard_mod_17_search.py`, with the
modulus changed; that module fixes the modulus 17, so the functions are
restated here.

Every seed is a Goethals-Seidel array of four cyclic sign words, or two such
arrays over cyclic groups of orders u and v joined by a four-by-four connector
(order 4(u+v)).  A word is stored as a bit mask: bit t is set exactly when the
entry at position t is -1.

Plain seed of order 4n: four words on Z_n whose periodic autocorrelations sum
to 0 modulo 23 at every nonzero shift.

Joined seed of order 4(u+v): words a on Z_u with autocorrelation sum -4v and
words b on Z_v with autocorrelation sum -4u (both modulo 23), together with the
row-sum identity  RT(F) D^T + D RT(G)^T = 0  for the row sums F of a and G of b,
where RT is the four-by-four pattern of block row sums of the Goethals-Seidel
array and D = RT(1,1,1,1).

Method.  The words on the large group are constant on the orbits of a subgroup H
of the units of Z_n acting by multiplication.  Their autocorrelations are then
constant on H-orbits of shifts, so only a few conditions remain.  A meet in the
middle over pairs of words solves them: exhaustively when the orbit count is
small, otherwise on a pseudorandom sample drawn with the fixed generator seed
below.  The small side of a joined seed consists of elementary words: the
constant word, the word with a single -1, and quadratic-character words.

Which orders need a seed is decided by `hadamard_mod_23_plan.py --seed-orders`.
PLAIN lists the quarter orders for which the plain search succeeds.  For the
others the plain search finds nothing (no admissible subgroup, or an empty
exhaustive or sampled search), and JOINED records the order v of the small
group.  It was found by trying v = 1, 2, 3, ...; for 167, 269 and 1187 the
splits were tried in parallel and the recorded v is a successful one, not
necessarily the least.  `--scan` repeats the sequential scan from v = 1 instead
of using the recorded value (slow: several minutes to hours per order).

The search only proposes masks.  `hadamard_mod_23_plan.py` verifies each one with
exact integer arithmetic, and Lean checks them again in the kernel.

Run:  .venv/bin/python search/Wiki2/hadamard_mod_23_search.py [--jobs N] [--scan]
It prints the dictionary stored in `hadamard_mod_23_seeds.py`.
"""
import argparse
import itertools
import math
from math import gcd
from multiprocessing import Pool

import numpy as np

MOD = 23
RNG_SEED = 1
SAMPLE = 16384          # sampled words per attempt on the large side of a joined seed
PLAIN_SAMPLE = 2048     # sampled words per attempt for a plain seed
MAX_CONDITIONS = 13

# quarter orders n (order 4n) handled by four words on Z_n
PLAIN = [39, 43, 65, 67, 89, 109, 133, 149, 151, 153, 183, 213, 223, 235, 239, 245, 249,
         251, 259, 267, 275, 295, 305, 329, 335, 341, 377, 389, 397, 401, 409, 413, 423,
         433, 435, 451, 455, 473, 475, 493, 515, 519, 527, 539, 543, 573, 589, 611, 689,
         703, 749, 757, 773, 781, 795, 865, 919, 933, 941, 965, 979, 1003, 1011, 1033,
         1049]
# quarter order n -> order v of the small group of a joined pair on Z_(n-v) and Z_v
JOINED = {59: 23, 103: 1, 107: 19, 167: 19, 179: 1, 193: 11, 269: 73, 317: 31, 343: 41,
          359: 73, 443: 5, 479: 37, 643: 41, 1103: 1, 1187: 331}
SCAN = False


# ---------------------------------------------------------------- exact checks
def popcount(x):
    return bin(x).count('1')


def autocorr(n, a, s):
    """Signed periodic autocorrelation at shift s of the word with mask a."""
    full = (1 << n) - 1
    a &= full
    rot = ((a >> s) | (a << (n - s))) & full
    return n - 2 * popcount(a ^ rot)


def row_totals(s):
    return [[s[0], s[1], s[2], s[3]], [-s[1], s[0], s[3], -s[2]],
            [-s[2], -s[3], s[0], s[1]], [-s[3], s[2], -s[1], s[0]]]


CONNECTOR = row_totals([1, 1, 1, 1])


def compatible(F, G):
    A, B = row_totals(F), row_totals(G)
    return all((sum(A[i][k] * CONNECTOR[j][k] for k in range(4)) +
                sum(CONNECTOR[i][k] * B[j][k] for k in range(4))) % MOD == 0
               for i in range(4) for j in range(4))


def check_plain(n, masks):
    return all(sum(autocorr(n, a, s) for a in masks) % MOD == 0 for s in range(1, n))


def check_joined(u, v, a, b):
    left = all((sum(autocorr(u, x, s) for x in a) + 4 * v) % MOD == 0 for s in range(1, u))
    right = all((sum(autocorr(v, x, s) for x in b) + 4 * u) % MOD == 0 for s in range(1, v))
    F = [u - 2 * popcount(x) for x in a]
    G = [v - 2 * popcount(x) for x in b]
    return left and right and compatible(F, G)


# ---------------------------------------------------------- multiplier orbits
def closure(n, gens):
    group = {1}
    stack = [1]
    while stack:
        x = stack.pop()
        for g in gens:
            y = x * g % n
            if y not in group:
                group.add(y)
                stack.append(y)
    return frozenset(group)


def subgroups(n, limit=3000):
    """Cyclic subgroups of the unit group and joins of two of them."""
    cyclic = {}
    for g in range(1, n):
        if gcd(g, n) == 1:
            cyclic.setdefault(closure(n, [g]), g)
    subs = dict(cyclic)
    items = sorted(cyclic.items(), key=lambda kv: (len(kv[0]), kv[1]))
    for (a, ga), (b, gb) in itertools.combinations(items, 2):
        if len(subs) > limit:
            break
        if a <= b or b <= a:
            continue
        subs.setdefault(closure(n, [ga, gb]), None)
    return sorted(subs, key=lambda h: (len(h), sorted(h)))


def orbits(n, H):
    index = [-1] * n
    orbs = []
    for s in range(n):
        if index[s] < 0:
            orbit = sorted({s * h % n for h in H})
            for t in orbit:
                index[t] = len(orbs)
            orbs.append(orbit)
    return orbs, index


def shift_classes(n, orbs, index):
    """One representative shift for each orbit pair {O, -O} of nonzero shifts."""
    classes = {}
    for i, orbit in enumerate(orbs):
        if orbit[0] != 0:
            classes.setdefault(min(i, index[(-orbit[0]) % n]), orbit[0])
    return sorted(classes.values())


def candidates(n, signed):
    """Subgroups ordered by number of conditions.  `slack` is the base-2 surplus
    of free sign choices over conditions."""
    out = []
    for H in subgroups(n):
        orbs, index = orbits(n, H)
        k = len(orbs)
        c = len(shift_classes(n, orbs, index))
        bits = 4 * k if signed else 4 * (k - 1)
        slack = bits - c * math.log2(MOD) - (12.4 if signed else 0)
        out.append((c, k, -len(H), sorted(H), slack))
    out.sort(key=lambda t: t[:4])
    return [(c, k, frozenset(H), slack) for c, k, _, H, slack in out]


def orbit_tables(n, H):
    orbs, index = orbits(n, H)
    reps = shift_classes(n, orbs, index)
    k = len(orbs)
    M = np.zeros((len(reps), k, k), dtype=np.int64)
    for si, s in enumerate(reps):
        for t in range(n):
            M[si, index[t], index[(t + s) % n]] += 1
    return orbs, index, M


def mask_of(orbs, signs):
    mask = 0
    for orbit, sign in zip(orbs, signs):
        if sign < 0:
            for t in orbit:
                mask |= 1 << t
    return mask


# ------------------------------------------------------------------ plain seeds
def plain_search(n):
    rng = np.random.default_rng(RNG_SEED)
    for c, k, H, slack in candidates(n, False):
        if slack < 2 or c > MAX_CONDITIONS:
            continue
        orbs, index, M = orbit_tables(n, H)
        zero = index[0]
        others = [i for i in range(k) if i != zero]
        total = 1 << (k - 1)
        power = np.array([MOD ** i for i in range(c)], dtype=np.int64)
        for _ in range(6):
            if total <= PLAIN_SAMPLE:
                codes = np.arange(total, dtype=np.int64)
            else:
                codes = np.unique(rng.integers(0, total, size=PLAIN_SAMPLE, dtype=np.int64))
            X = np.ones((len(codes), k), dtype=np.int64)
            X[:, others] = 1 - 2 * ((codes[:, None] >> np.arange(k - 1)[None, :]) & 1)
            P = np.einsum('wi,sij,wj->ws', X, M, X) % MOD
            ii, jj = np.triu_indices(len(codes))
            S = (P[ii] + P[jj]) % MOD
            A = S @ power
            B = ((-S) % MOD) @ power
            order = np.argsort(A, kind='stable')
            sortedA = A[order]
            pos = np.minimum(np.searchsorted(sortedA, B), len(sortedA) - 1)
            hit = np.nonzero(sortedA[pos] == B)[0]
            if len(hit):
                h = int(hit[0])
                first = int(order[pos[h]])
                quad = [ii[first], jj[first], ii[h], jj[h]]
                masks = [mask_of(orbs, X[q]) for q in quad]
                assert check_plain(n, masks)
                return {'kind': 'plain', 'n': n, 'multipliers': len(H), 'masks': masks}
            if total <= PLAIN_SAMPLE:
                break
    return None


# ----------------------------------------------------------------- joined seeds
def is_prime(p):
    return p > 1 and all(p % d for d in range(2, int(p ** 0.5) + 1))


def character_mask(v):
    """Negative positions of the word with +1 at zero and the quadratic character elsewhere."""
    squares = {x * x % v for x in range(1, v)}
    return sum(1 << t for t in range(1, v) if t not in squares)


def elementary_quadruples(v, u):
    """Quadruples of elementary words on Z_v with autocorrelation sum -4u modulo 23.
    Entries are (mask, row sum)."""
    out = []
    kinds = [(0, v, v), (1, v - 4, v - 2)]             # (mask, autocorrelation, row sum)
    if is_prime(v) and v % 4 == 3:
        kinds.append((character_mask(v), -1, 1))
    for combo in itertools.combinations_with_replacement(kinds, 4):
        if v == 1 or (sum(k[1] for k in combo) + 4 * u) % MOD == 0:
            out.append([(k[0], k[2]) for k in combo])
    if is_prime(v) and v % 4 == 1:
        qa = character_mask(v)
        qb = ((1 << v) - 2) & ~qa
        pair = [(qa, 1), (qb, 1)]                       # autocorrelations sum to -2
        for combo in itertools.combinations_with_replacement(kinds, 2):
            if (sum(k[1] for k in combo) - 2 + 4 * u) % MOD == 0:
                out.append([(k[0], k[2]) for k in combo] + pair)
        if (4 * u - 4) % MOD == 0:
            out.append(pair + pair)
    return out


def required_row_sums(G):
    """The row sums F modulo 23 forced by the connector identity for given G."""
    D = np.array(CONNECTOR)
    R = (-(D @ np.array(row_totals(G)).T @ D) * pow(4, -1, MOD)) % MOD
    F = tuple(int(x) for x in R[0])
    assert compatible(F, G)
    return F


def joined_search_split(n, v):
    u = n - v
    targets = {}
    full = (1 << v) - 1
    for combo in elementary_quadruples(v, u):
        for perm in sorted(set(itertools.permutations(range(4)))):
            for signs in itertools.product([1, -1], repeat=4):
                words = [combo[p] for p in perm]
                masks = [w[0] if s == 1 else (~w[0]) & full for w, s in zip(words, signs)]
                G = [s * w[1] for w, s in zip(words, signs)]
                targets.setdefault(required_row_sums(G), masks)
    if not targets:
        return None
    rng = np.random.default_rng(RNG_SEED)
    target = (-4 * v) % MOD
    for c, k, H, slack in candidates(u, True):
        if slack < 0 or c > 12:
            continue
        orbs, index, M = orbit_tables(u, H)
        sizes = np.array([len(o) for o in orbs])
        total = 1 << k
        power = np.array([MOD ** i for i in range(c)], dtype=np.int64)
        for _ in range(3):
            if total <= SAMPLE:
                codes = np.arange(total, dtype=np.int64)
            else:
                codes = np.unique(rng.integers(0, total, size=SAMPLE, dtype=np.int64))
            X = 1 - 2 * ((codes[:, None] >> np.arange(k)[None, :]) & 1)
            P = np.einsum('wi,sij,wj->ws', X, M, X) % MOD
            sums = (X @ sizes) % MOD
            by_sum = [np.nonzero(sums == r)[0] for r in range(MOD)]
            for F, b in targets.items():
                L = [by_sum[r] for r in F]
                if min(len(x) for x in L) == 0:
                    continue
                A = ((P[L[0]][:, None, :] + P[L[1]][None, :, :]) % MOD).reshape(-1, c) @ power
                B = ((target - P[L[2]][:, None, :] - P[L[3]][None, :, :]) % MOD).reshape(-1, c) @ power
                common = np.intersect1d(A, B)
                if len(common):
                    key = common[0]
                    ia = int(np.nonzero(A == key)[0][0])
                    ib = int(np.nonzero(B == key)[0][0])
                    quad = [L[0][ia // len(L[1])], L[1][ia % len(L[1])],
                            L[2][ib // len(L[3])], L[3][ib % len(L[3])]]
                    a = [mask_of(orbs, X[q]) for q in quad]
                    assert check_joined(u, v, a, b)
                    return {'kind': 'joined', 'u': u, 'v': v, 'multipliers': len(H),
                            'left': a, 'right': b}
            if total <= SAMPLE:
                break
    return None


def joined_search(n):
    """First split n = u + v, v = 1, 2, ..., at which the joined search succeeds."""
    for v in range(1, n // 2):
        if elementary_quadruples(v, n - v):
            found = joined_search_split(n, v)
            if found:
                return found
    return None


def solve(n):
    if n in PLAIN:
        return 4 * n, plain_search(n)
    if SCAN:
        return 4 * n, joined_search(n)
    return 4 * n, joined_search_split(n, JOINED[n])


def render(result):
    lines = ['SEEDS = {']
    for order in sorted(result):
        item = result[order]
        lines.append(f'    {order}: {{')
        for key, value in item.items():
            if isinstance(value, list):
                lines.append(f"        '{key}': [")
                lines.extend(f'            {hex(m)},' for m in value)
                lines.append('        ],')
            else:
                lines.append(f"        '{key}': {value!r},")
        lines.append('    },')
    lines.append('}')
    return '\n'.join(lines)


def init(scan):
    global SCAN
    SCAN = scan


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--jobs', type=int, default=8)
    parser.add_argument('--scan', action='store_true',
                        help='rescan the split of every joined seed from v = 1')
    args = parser.parse_args()
    with Pool(args.jobs, initializer=init, initargs=(args.scan,)) as pool:
        found = dict(pool.map(solve, PLAIN + sorted(JOINED), chunksize=1))
    missing = [order for order, item in found.items() if item is None]
    assert not missing, missing
    print(render(found))
