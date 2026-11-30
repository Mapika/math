"""Plan and exact certificate for 19-modular Hadamard matrices at every multiple of four.

MH(n) below means: an n x n matrix with entries +-1 whose distinct rows have
inner product divisible by 19.

Induction.  Let n be a multiple of four with n > 3952 and r = n mod 19.
  r = 0, 4      the all-ones matrix J and J - 2I.
  r = 1         regular square: the Paley matrix of order 20 gives a sign matrix
                of order 400 with row sums 20 and orthogonal rows; it turns MH(t)
                into MH(t + 399) whenever t = 1 (mod 19).  Four applications
                give the step 1596.
  other r       skew-core block: a skew Hadamard matrix of order p + 1 and an
                MH(q + 1) with p q = 1 (mod 19) turn MH(t) into MH(t + p q - 1)
                whenever t = q + 1 (mod 19).  The pairs (p, q) are in STEPS.
Every step is at most 3952 and divisible by four, so the claim follows from the
988 orders 4, 8, ..., 3952.

Finite range.  Each order n <= 3952 divisible by four gets one RULE:
  zero / four   n = 0, 4 (mod 19)
  skew          n <= 128: an explicit ordinary skew Hadamard matrix is formalized
  paley p k     n = p^k + 1,       p^k = 3 (mod 4)
  paleyII p k   n = 2 (p^k + 1),   p^k = 1 (mod 4)
  tensor a b    n = a b with smaller certified orders a, b
  words p k w   n = 4 p^k, p^k = 3 (mod 4): Goethals-Seidel array of four words on
                the field of order p^k, each constant (code 0, autocorrelation q),
                a negative singleton (code 1, q - 4) or a Paley word (code 2, -1),
                whose autocorrelations sum to 0 modulo 19
  regular t     n = t + 399, t = 1 (mod 19) certified
  plane t       n = t + 1406, t = 15 (mod 19) certified: the signed design of
                PG(2,37), parameters (1407, 38, 1)
  block p q t   n = t - 1 + p q, with p = 3 (mod 4), p <= 127, q + 1 and t smaller
                certified orders, t = q + 1 (mod 19), p q = 1 (mod 19)
  seed          an explicit matrix
Auxiliary orders not divisible by four (ingredients only) use the same rules,
plus the trivial orders one and two.

Seeds.  45 orders remain.  Orders 404 and 452 are two-circulant matrices from
published periodic Golay pairs of lengths 202 and 226 (ordinary Hadamard
matrices).  The other 43 are in `hadamard_mod_19_seeds.py`, found by
`hadamard_mod_19_search.py`; they are checked here with exact integers.

Run:  .venv/bin/python search/Wiki2/hadamard_mod_19_plan.py [--details] [--dense]
      ... --lean-table  /  --lean-seeds  /  --lean-joined   print the generated Lean modules.
"""
import argparse
from math import isqrt

from hadamard_mod_19_search import autocorr, check_joined, check_plain
from hadamard_mod_19_seeds import SEEDS

MOD = 19
LIMIT = 3952

# residue -> (p, q): skew order p + 1, inner order q + 1, step p q - 1
STEPS = {2: (39, 39), 3: (67, 59), 5: (43, 23), 6: (23, 43), 7: (35, 63), 8: (11, 7),
         9: (31, 27), 10: (55, 47), 11: (59, 67), 12: (7, 11), 13: (27, 31),
         14: (3, 51), 15: (15, 71), 16: (71, 15), 17: (63, 35), 18: (47, 55)}
REGULAR = 399   # regular square of the Paley matrix of order 20, residue 1
PLANE = 1406    # PG(2,37), residue 15

# Periodic Golay pairs (integer autocorrelations sum to zero), as certified in
# Unsolved/Papers/HadamardGolayData.lean.  Both are from Dokovic and Kotsireas,
# https://arxiv.org/abs/1310.5773 : length 202 in section 3.5, length 226 in
# section 3.6.
GOLAY = {
    202: (0x1cacda7e1bd1b7588651684f18562041f5927aec74c57f4ba14,
          0x3060236304a0ef70374545dccb0becd122f0a53828c1233dbda),
    226: (0x49ac6f729d51b3af31cab81a9b4fa7292807665502628b70d809867a,
          0x1b149c087fa0476d041c355f5ee58c248b413c346262ddd2e2fe8f120),
}
SEED_ORDERS = sorted(list(SEEDS) + [2 * length for length in GOLAY])


def prime_power(n):
    if n < 2:
        return None
    p = next((d for d in range(2, isqrt(n) + 1) if n % d == 0), n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return (p, k) if n == 1 else None


def word_value(q, code):
    """Autocorrelation modulo 19 of an elementary word on a field of order q."""
    return q if code == 0 else q + 15 if code == 1 else 18


def words_rule(n):
    if n % 4:
        return None
    q = n // 4
    pk = prime_power(q)
    if not pk or q % 4 != 3:
        return None
    for paley in range(1, 5):
        for single in range(0, 5 - paley):
            codes = [0] * (4 - paley - single) + [1] * single + [2] * paley
            if sum(word_value(q, c) for c in codes) % MOD == 0:
                return ('words',) + pk + tuple(codes)
    return None


def build():
    rule = {}

    def derive(n):
        r = n % MOD
        if n == 1:
            return ('one',)
        if n == 2:
            return ('two',)
        if r == 0:
            return ('zero',)
        if r == 4:
            return ('four',)
        if n % 4 == 0 and n <= 128:
            return ('skew',)
        if n % 4 == 0 and prime_power(n - 1):
            return ('paley',) + prime_power(n - 1)
        if n % 4 == 0 and (n // 2 - 1) % 4 == 1 and prime_power(n // 2 - 1):
            return ('paleyII',) + prime_power(n // 2 - 1)
        for a in range(2, isqrt(n) + 1):
            if n % a == 0 and a in rule and n // a in rule:
                return ('tensor', a, n // a)
        if words_rule(n):
            return words_rule(n)
        if n in SEED_ORDERS:
            return ('seed',)
        if r == 1 and n - REGULAR in rule:
            return ('regular', n - REGULAR)
        if r == 15 and n - PLANE in rule:
            return ('plane', n - PLANE)
        for p in range(3, 128, 4):
            if (p * (r - 1)) % MOD != 1:
                continue
            for inner in sorted(rule):
                if inner % MOD != r or inner >= n:
                    continue
                q = inner - 1
                t = n + 1 - p * q
                if 1 <= t < n and t in rule:
                    return ('block', p, q, t)
        return None

    for n in range(1, LIMIT + 1):
        found = derive(n)
        if found:
            rule[n] = found
    return rule


def dependencies(item):
    kind = item[0]
    if kind == 'tensor':
        return [item[1], item[2]]
    if kind in ('plane', 'regular'):
        return [item[1]]
    if kind == 'block':
        return [item[2] + 1, item[3]]
    return []


def needed(rule):
    """Multiples of four and the auxiliary orders they depend on."""
    keep = {n for n in range(4, LIMIT + 1, 4)}
    stack = sorted(keep)
    while stack:
        n = stack.pop()
        for d in dependencies(rule[n]):
            if d not in keep:
                keep.add(d)
                stack.append(d)
    return keep


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def justified(n, item, table):
    """Independent restatement of the Lean predicate `justified`."""
    def prior(a):
        return a < n and (a == 0 or a in table)
    kind = item[0]
    if kind == 'zero':
        return n % MOD == 0
    if kind == 'four':
        return n % MOD == 4
    if kind == 'one':
        return n == 1
    if kind == 'two':
        return n == 2
    if kind == 'seed':
        return n in SEED_ORDERS
    if kind == 'skew':
        return 0 < n <= 128 and n % 4 == 0
    if kind == 'paley':
        _, p, k = item
        return is_prime(p) and p != 2 and k != 0 and p ** k % 4 == 3 and n == p ** k + 1
    if kind == 'paleyII':
        _, p, k = item
        return is_prime(p) and p != 2 and k != 0 and p ** k % 4 == 1 and n == 2 * (p ** k + 1)
    if kind == 'tensor':
        _, a, b = item
        return prior(a) and prior(b) and n == a * b
    if kind == 'regular':
        t = item[1]
        return prior(t) and t % MOD == 1 and n == t + REGULAR
    if kind == 'plane':
        t = item[1]
        return prior(t) and t % MOD == 15 and n == t + PLANE
    if kind == 'block':
        _, p, q, t = item
        return (p % 4 == 3 and p <= 127 and prior(q + 1) and prior(t) and 0 < t
                and t % MOD == (q + 1) % MOD and (p * q) % MOD == 1 and n == t - 1 + p * q)
    if kind == 'words':
        _, p, k, a, b, c, d = item
        q = p ** k
        return (is_prime(p) and p != 2 and k != 0 and q % 4 == 3 and n == 4 * q
                and sum(word_value(q, w) for w in (a, b, c, d)) % MOD == 0)
    return False


def check_steps():
    """Side conditions of the reduction of large orders."""
    assert set(STEPS) | {0, 1, 4} == set(range(MOD))
    for r, (p, q) in STEPS.items():
        assert p % 4 == 3 and p + 1 <= 128
        assert (q + 1) % 4 == 0 and (q + 1) % MOD == r and q + 1 <= LIMIT
        assert (p * q) % MOD == 1 and (p * q) % 4 == 1 and 1 < p * q <= LIMIT + 1
    # regular square of a Hadamard matrix of order 20: row sums 20, distinct rows 0
    assert 20 % MOD == 1 and 400 % MOD == 1 and REGULAR == 400 - 1
    assert 4 * REGULAR <= LIMIT and (4 * REGULAR) % 4 == 0
    # PG(2, 37): v points, k points on a line, lam on two lines
    f, residue = 37, 15
    v, k, lam = f * f + f + 1, f + 1, 1
    assert v == PLANE + 1 and v % MOD == 1 and k % MOD == 0
    # signed block J - 2D: row sum v - 2k = 1, distinct rows v - 4k + 4 lam = 1 - residue
    assert (v - 2 * k) % MOD == 1 and (v - 4 * k + 4 * lam) % MOD == (1 - residue) % MOD


def check_seeds():
    for order, item in SEEDS.items():
        if item['kind'] == 'plain':
            assert order == 4 * item['n'] and len(item['masks']) == 4
            assert all(0 <= m < 1 << item['n'] for m in item['masks'])
            assert check_plain(item['n'], item['masks']), order
        else:
            u, v = item['u'], item['v']
            assert order == 4 * (u + v)
            assert all(0 <= m < 1 << u for m in item['left'])
            assert all(0 <= m < 1 << v for m in item['right'])
            assert check_joined(u, v, item['left'], item['right']), order
    for length, (a, b) in GOLAY.items():
        assert all(autocorr(length, a, s) + autocorr(length, b, s) == 0 for s in range(1, length))


def gs_array(n, masks):
    """The Goethals-Seidel array of Unsolved/Papers/HadamardGoethalsSeidel.lean:
    row (i, x), column (j, y), with four cyclic words a, b, c, d on Z_n."""
    import numpy as np
    a, b, c, d = (np.array([-1 if (m >> t) & 1 else 1 for t in range(n)]) for m in masks)
    x = np.arange(n)[:, None]
    y = np.arange(n)[None, :]
    diff, minus, plus = (y - x) % n, (-x - y) % n, (x + y) % n
    return np.block([[a[diff], b[minus], c[minus], d[minus]],
                     [-b[minus], a[diff], d[plus], -c[plus]],
                     [-c[minus], -d[plus], a[diff], b[plus]],
                     [-d[minus], c[plus], -b[plus], a[diff]]])


def dense_matrix(order):
    """The full sign matrix of a seed."""
    import numpy as np
    item = SEEDS[order]
    if item['kind'] == 'plain':
        return gs_array(item['n'], item['masks'])
    u, v = item['u'], item['v']
    connector = np.array([[1, 1, 1, 1], [-1, 1, 1, -1], [-1, -1, 1, 1], [-1, 1, -1, 1]])
    corner = np.kron(connector, np.ones((u, v), dtype=np.int64))
    other = np.kron(connector, np.ones((v, u), dtype=np.int64))
    return np.block([[gs_array(u, item['left']), corner], [other, gs_array(v, item['right'])]])


def check_dense():
    """Entry-by-entry check of H H^T = n I modulo 19 for every explicit seed."""
    import numpy as np
    for order in sorted(SEEDS):
        H = dense_matrix(order)
        assert H.shape == (order, order) and set(np.unique(H).tolist()) == {-1, 1}
        gram = np.rint(H.astype(np.float64) @ H.T.astype(np.float64)).astype(np.int64)
        assert not ((gram - order * np.eye(order, dtype=np.int64)) % MOD).any(), order
    for length, (a, b) in GOLAY.items():
        # the two-circulant layout of `construct_pair`: a at x + y, b at x - y
        x = np.arange(length)[:, None]
        y = np.arange(length)[None, :]
        wa = np.array([-1 if (a >> t) & 1 else 1 for t in range(length)])
        wb = np.array([-1 if (b >> t) & 1 else 1 for t in range(length)])
        A, B = wa[(x + y) % length], wb[(x - y) % length]
        H = np.block([[A, B], [-B, A]])
        assert (H @ H.T == 2 * length * np.eye(2 * length, dtype=np.int64)).all()


def lean_rule(item):
    kind = item[0]
    if kind in ('zero', 'four', 'one', 'two', 'seed', 'skew'):
        return '.' + kind
    return '.' + kind + ''.join(f' {x}' for x in item[1:])


def lean_table(rule, keep):
    rows = ['.zero'] + [lean_rule(rule[n]) for n in range(4, LIMIT + 1, 4)]
    aux = sorted(n for n in keep if n % 4)
    out = []
    out.append('''import Mathlib.Data.Nat.Basic

/-!
STATUS: PARTIAL

# The derivation table for modulus nineteen

Data only, generated by `search/Wiki2/hadamard_mod_19_plan.py --lean-table`.
Entry `i` of `rows` names the rule deriving a 19-modular Hadamard matrix of
order `4*i` from smaller orders, for every order up to 3952. `auxiliaryRows`
does the same for the orders not divisible by four that occur as ingredients.
The rules are interpreted and checked in `HadamardModNineteen.lean`. Nothing
is proved here.
-/

namespace HadamardModNineteenTable

/-- One construction step. See `HadamardModNineteen.justified` for the meaning. -/
inductive Rule where
  | absent | zero | four | one | two | seed | skew
  | paley (p k : ℕ) | paleyII (p k : ℕ) | tensor (a b : ℕ)
  | regular (t : ℕ) | plane (t : ℕ) | block (p q t : ℕ)
  | words (p k a b c d : ℕ)
  deriving DecidableEq, Inhabited

/-- The orders supplied by explicit matrices. -/
def seedOrders : List ℕ := ''' + str(SEED_ORDERS) + '''

/-- The entry at index `i` derives order `4*i`. -/
def rows : Array Rule := #[''')
    for i in range(0, len(rows), 6):
        chunk = ', '.join(rows[i:i + 6])
        out.append('    ' + chunk + (',' if i + 6 < len(rows) else ']'))
    out.append('')
    out.append('/-- Orders not divisible by four that occur only as ingredients. -/')
    out.append('def auxiliaryRows : Array (ℕ × Rule) := #[')
    entries = [f'({n}, {lean_rule(rule[n])})' for n in aux]
    for i in range(0, len(entries), 4):
        chunk = ', '.join(entries[i:i + 4])
        out.append('    ' + chunk + (',' if i + 4 < len(entries) else ']'))
    out.append('')
    out.append('end HadamardModNineteenTable')
    return '\n'.join(out) + '\n'


SEED_HEADER = '''import Unsolved.Papers.HadamardModNineteenSteps

/-!
STATUS: PARTIAL

# {title}

Each theorem is one 19-modular Hadamard matrix at a single order. The data
were found by the multiplier-orbit search in
`search/Wiki2/hadamard_mod_19_search.py` and this file is generated by
`search/Wiki2/hadamard_mod_19_plan.py {flag}`. A set bit `t` of a mask
is a negative sign at position `t` of a cyclic word.

{body}
No matrix here is claimed to be an ordinary Hadamard matrix. The search
supplies only the input bits.
-/

namespace {namespace}
open HadamardModular HadamardModNineteenSteps
set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''


def lean_certified(names, namespace):
    out = ['/-- The orders certified in this file. -/']
    out.append(f'def orders : List ℕ := {names}')
    out.append('')
    out.append('theorem certified (n : ℕ) (h : n ∈ orders) : HasMH 19 n := by')
    out.append('  simp only [orders, List.mem_cons, List.not_mem_nil, or_false] at h')
    out.append('  rcases h with ' + '|'.join(['h'] * len(names)) + ' <;> subst n')
    for order in names:
        out.append(f'  · exact order{order}')
    out.append('')
    out.append('#print axioms certified')
    out.append('')
    out.append(f'end {namespace}')
    return out


def lean_seeds():
    names = sorted(o for o in SEEDS if SEEDS[o]['kind'] == 'plain')
    out = [SEED_HEADER.format(
        title=f'{len(names)} explicit four-word seed matrices modulo nineteen',
        flag='--lean-seeds', namespace='HadamardModNineteenSeeds',
        body='''An order `4n` is the Goethals–Seidel array of four words on the cyclic group
of order `n`; the kernel checks that the four periodic autocorrelations sum
to a multiple of 19 at each nonzero shift.''')]
    for order in names:
        item = SEEDS[order]
        a, b, c, d = (hex(m) for m in item['masks'])
        out.append(f'''theorem order{order} : HasMH 19 {order} :=
  HadamardMaskCheck.of_masks (m:=19) (n:={item['n']})
    {a}
    {b}
    {c}
    {d} (by decide +kernel)
''')
    out.extend(lean_certified(names, 'HadamardModNineteenSeeds'))
    return '\n'.join(out) + '\n'


def lean_joined():
    names = sorted(o for o in SEEDS if SEEDS[o]['kind'] == 'joined')
    out = [SEED_HEADER.format(
        title=f'{len(names)} explicit joined seed matrices modulo nineteen',
        flag='--lean-joined', namespace='HadamardModNineteenJoined',
        body='''An order `4(u+v)` joins two Goethals–Seidel arrays over cyclic groups of
orders `u` and `v`; the kernel checks both autocorrelation conditions and
the sixteen cross products of block row sums.''')]
    for order in names:
        item = SEEDS[order]
        u, v = item['u'], item['v']
        left = ',\n    '.join(hex(m) for m in item['left'])
        right = ',\n    '.join(hex(m) for m in item['right'])
        out.append(f'''private def left{order} : Fin 4 → ℕ :=
  ![{left}]

private def right{order} : Fin 4 → ℕ :=
  ![{right}]

theorem order{order} : HasMH 19 {order} :=
  joined (u:={u}) (v:={v}) left{order} right{order}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
''')
    out.extend(lean_certified(names, 'HadamardModNineteenJoined'))
    return '\n'.join(out) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--details', action='store_true')
    parser.add_argument('--lean-table', action='store_true')
    parser.add_argument('--lean-seeds', action='store_true')
    parser.add_argument('--lean-joined', action='store_true')
    parser.add_argument('--dense', action='store_true',
                        help='also build every seed matrix and check its Gram matrix entrywise')
    args = parser.parse_args()

    check_steps()
    check_seeds()
    rule = build()
    missing = [n for n in range(4, LIMIT + 1, 4) if n not in rule]
    assert not missing, missing
    keep = needed(rule)
    table = {n: rule[n] for n in keep}
    assert all(justified(n, item, table) for n, item in table.items())
    used_seeds = sorted(n for n in table if table[n][0] == 'seed')
    assert used_seeds == SEED_ORDERS, (used_seeds, SEED_ORDERS)

    if args.lean_table:
        print(lean_table(rule, keep), end='')
        return
    if args.lean_seeds:
        print(lean_seeds(), end='')
        return
    if args.lean_joined:
        print(lean_joined(), end='')
        return

    from collections import Counter
    counts = Counter(table[n][0] for n in range(4, LIMIT + 1, 4))
    print(f'modulus {MOD}: every multiple of four reduces to the orders <= {LIMIT}')
    print(f'  rules used at the {LIMIT // 4} multiples of four: {dict(sorted(counts.items()))}')
    print(f'  auxiliary orders: {len([n for n in keep if n % 4])}')
    print(f'  seed orders ({len(SEED_ORDERS)}): {SEED_ORDERS}')
    print(f'  of these, new modular matrices ({len(SEEDS)}): {sorted(SEEDS)}')
    print('  all seeds verified by exact integer arithmetic')
    if args.dense:
        check_dense()
        print('  full Gram matrices of all seeds verified entry by entry')
    if args.details:
        for r in range(MOD):
            if r in STEPS:
                p, q = STEPS[r]
                print(f'  r={r:2}: skew order {p + 1}, inner order {q + 1}, step {p * q - 1}')
            elif r == 1:
                print(f'  r= 1: regular square of order 400, step {REGULAR}, four times {4 * REGULAR}')
            else:
                print(f'  r={r:2}: direct')
        for order in sorted(SEEDS):
            item = SEEDS[order]
            if item['kind'] == 'plain':
                print(f'  seed {order}: four words on Z_{item["n"]}, residue {order % MOD}')
            else:
                print(f'  seed {order}: joined Z_{item["u"]} and Z_{item["v"]}, residue {order % MOD}')


if __name__ == '__main__':
    main()
