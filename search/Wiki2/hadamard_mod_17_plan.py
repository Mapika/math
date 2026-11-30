"""Plan and exact certificate for 17-modular Hadamard matrices at every multiple of four.

MH(n) below means: an n x n matrix with entries +-1 whose distinct rows have
inner product divisible by 17.

Induction.  Let n be a multiple of four with n > 2584 and r = n mod 17.
  r = 0, 4      the all-ones matrix J and J - 2I.
  r = 1         PG(4,4): the 341-point design (341, 85, 21) turns MH(t) into
                MH(t + 340) whenever t = 1 (mod 17).
  r = 13        PG(2,16): the 273-point design (273, 17, 1) turns MH(t) into
                MH(t + 272) whenever t = 13 (mod 17).
  other r       skew-core block: a skew Hadamard matrix of order p + 1 and an
                MH(q + 1) with p q = 1 (mod 17) turn MH(t) into MH(t + p q - 1)
                whenever t = q + 1 (mod 17).  The pairs (p, q) are in STEPS.
Every step is at most 2584 and divisible by four, so the claim follows from the
646 orders 4, 8, ..., 2584.

Finite range.  Each order n <= 2584 divisible by four gets one RULE:
  zero / four   n = 0, 4 (mod 17)
  paley p k     n = p^k + 1,       p^k = 3 (mod 4)
  paleyII p k   n = 2 (p^k + 1),   p^k = 1 (mod 4)
  tensor a b    n = a b with smaller certified orders a, b
  words p k w   n = 4 p^k, p^k = 3 (mod 4): Goethals-Seidel array of four words on
                the field of order p^k, each constant (code 0, autocorrelation q),
                a negative singleton (code 1, q - 4) or a Paley word (code 2, -1),
                whose autocorrelations sum to 0 modulo 17
  plane t       n = t + 272, t = 13 (mod 17) certified
  solid t       n = t + 340, t = 1 (mod 17) certified
  block p q t   n = t - 1 + p q, with p = 3 (mod 4), p <= 127 (an explicit skew
                Hadamard matrix of order p + 1 is formalized), q + 1 and t smaller
                certified orders, t = q + 1 (mod 17), p q = 1 (mod 17)
  seed          an explicit matrix
Auxiliary orders not divisible by four (ingredients only) use the same rules,
plus the trivial orders one and two.

Seeds.  26 orders remain.  Orders 116 and 452 are two-circulant matrices from
published periodic Golay pairs of lengths 58 and 226 (ordinary Hadamard
matrices).  The other 24 are in `hadamard_mod_17_seeds.py`, found by
`hadamard_mod_17_search.py`; they are checked here with exact integers.

Run:  .venv/bin/python search/Wiki2/hadamard_mod_17_plan.py [--details] [--dense]
      ... --lean-table  /  --lean-seeds   print the generated Lean modules.
"""
import argparse
from math import isqrt

from hadamard_mod_17_search import autocorr, check_joined, check_plain, popcount
from hadamard_mod_17_seeds import SEEDS

MOD = 17
LIMIT = 2584

# residue -> (p, q): skew order p + 1, inner order q + 1, step p q - 1
STEPS = {2: (35, 35), 3: (43, 19), 5: (47, 55), 6: (7, 39), 7: (3, 23), 8: (39, 7),
         9: (15, 59), 10: (19, 43), 11: (63, 27), 12: (31, 11), 14: (55, 47),
         15: (11, 31), 16: (59, 15)}
PLANE = 272     # PG(2,16), residue 13
SOLID = 340     # PG(4,4), residue 1

# Periodic Golay pairs (integer autocorrelations sum to zero), as certified in
# Unsolved/Papers/HadamardGolayData.lean.  Length 58: Lumsden, Kotsireas and
# Bright, https://doi.org/10.5281/zenodo.12792345 .  Length 226: Dokovic and
# Kotsireas, https://arxiv.org/abs/1310.5773, section 3.6.
GOLAY = {
    58: (0x314941e23447ff, 0x14b464532826687),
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
    """Autocorrelation modulo 17 of an elementary word on a field of order q."""
    return q if code == 0 else q + 13 if code == 1 else 16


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
        if r == 1 and n - SOLID in rule:
            return ('solid', n - SOLID)
        if r == 13 and n - PLANE in rule:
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
    if kind in ('plane', 'solid'):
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
    if kind == 'paley':
        _, p, k = item
        return is_prime(p) and p != 2 and k != 0 and p ** k % 4 == 3 and n == p ** k + 1
    if kind == 'paleyII':
        _, p, k = item
        return is_prime(p) and p != 2 and k != 0 and p ** k % 4 == 1 and n == 2 * (p ** k + 1)
    if kind == 'tensor':
        _, a, b = item
        return prior(a) and prior(b) and n == a * b
    if kind == 'plane':
        t = item[1]
        return prior(t) and t % MOD == 13 and n == t + PLANE
    if kind == 'solid':
        t = item[1]
        return prior(t) and t % MOD == 1 and n == t + SOLID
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
    assert set(STEPS) | {0, 1, 4, 13} == set(range(MOD))
    for r, (p, q) in STEPS.items():
        assert p % 4 == 3 and p + 1 <= 128
        assert (q + 1) % 4 == 0 and (q + 1) % MOD == r and q + 1 <= LIMIT
        assert (p * q) % MOD == 1 and (p * q) % 4 == 1 and 1 < p * q <= LIMIT + 1
    # PG(d, f): v points, k points on a hyperplane, lam on two hyperplanes
    for f, d, residue, step in ((16, 2, 13, PLANE), (4, 4, 1, SOLID)):
        v = sum(f ** i for i in range(d + 1))
        k = sum(f ** i for i in range(d))
        lam = sum(f ** i for i in range(d - 1))
        assert v == step + 1 and v % MOD == 1 and k % MOD == 0 and step % 4 == 0
        # signed block J - 2D: row sum v - 2k = 1, distinct rows v - 4k + 4 lam = 1 - residue
        assert (v - 2 * k) % MOD == 1 and (v - 4 * k + 4 * lam) % MOD == (1 - residue) % MOD
        assert step <= LIMIT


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
    """Entry-by-entry check of H H^T = n I modulo 17 for every explicit seed."""
    import numpy as np
    for order in sorted(SEEDS):
        H = dense_matrix(order)
        assert H.shape == (order, order) and set(np.unique(H).tolist()) == {-1, 1}
        gram = np.rint(H.astype(np.float64) @ H.T.astype(np.float64)).astype(np.int64)
        assert not ((gram - order * np.eye(order, dtype=np.int64)) % MOD).any(), order
    for length, (a, b) in GOLAY.items():
        A = np.array([[-1 if (a >> ((y - x) % length)) & 1 else 1 for y in range(length)]
                      for x in range(length)])
        B = np.array([[-1 if (b >> ((x + y) % length)) & 1 else 1 for y in range(length)]
                      for x in range(length)])
        H = np.block([[A, B], [-B, A]])
        assert (H @ H.T == 2 * length * np.eye(2 * length, dtype=np.int64)).all()


def lean_rule(item):
    kind = item[0]
    if kind in ('zero', 'four', 'one', 'two', 'seed'):
        return '.' + kind
    return '.' + kind + ''.join(f' {x}' for x in item[1:])


def lean_table(rule, keep):
    rows = ['.zero'] + [lean_rule(rule[n]) for n in range(4, LIMIT + 1, 4)]
    aux = sorted(n for n in keep if n % 4)
    out = []
    out.append('''import Mathlib.Data.Nat.Basic

/-!
STATUS: PARTIAL

# The derivation table for modulus seventeen

Data only, generated by `search/Wiki2/hadamard_mod_17_plan.py --lean-table`.
Entry `i` of `rows` names the rule deriving a 17-modular Hadamard matrix of
order `4*i` from smaller orders, for every order up to 2584. `auxiliaryRows`
does the same for the orders not divisible by four that occur as ingredients.
The rules are interpreted and checked in `HadamardModSeventeen.lean`. Nothing
is proved here.
-/

namespace HadamardModSeventeenTable

/-- One construction step. See `HadamardModSeventeen.justified` for the meaning. -/
inductive Rule where
  | absent | zero | four | one | two | seed
  | paley (p k : ℕ) | paleyII (p k : ℕ) | tensor (a b : ℕ)
  | plane (t : ℕ) | solid (t : ℕ) | block (p q t : ℕ)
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
    out.append('end HadamardModSeventeenTable')
    return '\n'.join(out) + '\n'


def lean_seeds():
    out = ['''import Unsolved.Papers.HadamardModSeventeenSteps

/-!
STATUS: PARTIAL

# Twenty-four explicit seed matrices modulo seventeen

Each theorem is one 17-modular Hadamard matrix at a single order. The data
were found by the multiplier-orbit search in
`search/Wiki2/hadamard_mod_17_search.py` and this file is generated by
`search/Wiki2/hadamard_mod_17_plan.py --lean-seeds`. A set bit `t` of a mask
is a negative sign at position `t` of a cyclic word.

Nineteen orders `4n` are Goethals–Seidel arrays of four words on the cyclic
group of order `n`; the kernel checks that the four periodic autocorrelations
sum to a multiple of 17 at each nonzero shift. Five orders `4(u+v)` join two
such arrays over cyclic groups of orders `u` and `v`; the kernel checks both
autocorrelation conditions and the sixteen cross products of block row sums.
No matrix here is claimed to be an ordinary Hadamard matrix. The search
supplies only the input bits.
-/

namespace HadamardModSeventeenSeeds
open HadamardModular HadamardModSeventeenSteps
set_option maxRecDepth 100000
set_option maxHeartbeats 0
''']
    names = []
    for order in sorted(SEEDS):
        item = SEEDS[order]
        names.append(order)
        if item['kind'] == 'plain':
            a, b, c, d = (hex(m) for m in item['masks'])
            out.append(f'''theorem order{order} : HasMH 17 {order} :=
  HadamardMaskCheck.of_masks (m:=17) (n:={item['n']})
    {a}
    {b}
    {c}
    {d} (by decide +kernel)
''')
        else:
            u, v = item['u'], item['v']
            left = ',\n    '.join(hex(m) for m in item['left'])
            right = ',\n    '.join(hex(m) for m in item['right'])
            out.append(f'''private def left{order} : Fin 4 → ℕ :=
  ![{left}]

private def right{order} : Fin 4 → ℕ :=
  ![{right}]

theorem order{order} : HasMH 17 {order} :=
  joined (u:={u}) (v:={v}) left{order} right{order}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
''')
    out.append('/-- The orders certified in this file. -/')
    out.append(f'def orders : List ℕ := {names}')
    out.append('')
    out.append('theorem certified (n : ℕ) (h : n ∈ orders) : HasMH 17 n := by')
    out.append('  simp only [orders, List.mem_cons, List.not_mem_nil, or_false] at h')
    out.append('  rcases h with ' + '|'.join(['h'] * len(names)) + ' <;> subst n')
    for order in names:
        out.append(f'  · exact order{order}')
    out.append('')
    out.append('#print axioms certified')
    out.append('')
    out.append('end HadamardModSeventeenSeeds')
    return '\n'.join(out) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--details', action='store_true')
    parser.add_argument('--lean-table', action='store_true')
    parser.add_argument('--lean-seeds', action='store_true')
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
                print(f'  r= 1: PG(4,4), step {SOLID}')
            elif r == 13:
                print(f'  r=13: PG(2,16), step {PLANE}')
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
