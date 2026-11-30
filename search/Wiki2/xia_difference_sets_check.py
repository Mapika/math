"""Exact replay of the proof chain behind `HadamardAllModuli.XiaDifferenceSets`.

Source: M. Xia, T. Xia, J. Seberry and G. Zuo, "A new method for constructing
T-matrices", Australas. J. Combin. 32 (2005) 61-78.  Known theorem; this script
only replays it.  Everything is integer arithmetic (numpy int64 counts).

For each prime q = 8m+3 and each of the four labellings of the octic classes
obtained by changing the primitive element (exponent k in {1,3,5,7}), it checks

  Lemma 1 (i)-(iii)       half-line difference calculus
  Theorem 1 (2)-(6)       the eight subsets X_1..X_8 of F_q, cardinalities,
                          partition, the identity cited from [16], V = M U
  Theorem 3 (29)          the octic multiplication table of F_(q^2)
  Lemma 2 (31)            Delta D for 2t+1 half-lines and 4m+1-t full lines
  Theorem 6 (36)          the four sets, the four printed Delta D_i formulas
  Lean statement          sizes, even multiplicity, joint difference count,
                          literally as in `XiaDifferenceSets`, also for the sets
                          built exactly as in HadamardXiaSets.lean (zeta = (1+i)^e)
  Example 2               the classes printed for q = 11, multiplied directly
  Blueprint identities    Lemmas 4, 8, 11 (ii) of xia_difference_sets_blueprint.md

and reports every place where the printed statement has to be corrected.

Coordinates: the pair (a, b) in F_q x F_q is the element a*w + b of
F_q[w]/(w^2+1), as in Section 2 of the paper.  The Lean proof uses (re, im) =
(b, a); the three clauses are invariant under this automorphism of the group.

Usage:  .venv/bin/python search/Wiki2/xia_difference_sets_check.py [bound]
"""

import random
import sys
from math import gcd, isqrt

import numpy as np

# Rows i = 0..7, columns j = 0..7 of the printed table of <i,j> in Theorem 3.
PRINTED_TABLE = """00 01 02 01 04 01 02 01
10 10 12 01 01 01 01 07
20 01 20 17 02 01 02 12
10 01 01 10 01 17 12 01
00 10 20 10 00 10 20 10
10 01 17 12 01 10 01 01
20 17 02 01 02 12 20 01
10 12 01 01 01 01 17 10"""
PRINTED_TABLE = [row.split() for row in PRINTED_TABLE.split("\n")]

# The matrix M of (9): entry (r, j) is |X_{M[r][j]}|, minus one in row 0.
PRINTED_M = [[1, 2, 3, 4, 5, 6, 7, 8], [2, 1, 4, 3, 6, 5, 8, 7],
             [4, 3, 1, 2, 7, 8, 6, 5], [3, 4, 2, 1, 8, 7, 5, 6],
             [6, 5, 8, 7, 1, 2, 3, 4], [5, 6, 7, 8, 2, 1, 4, 3],
             [8, 7, 5, 6, 4, 3, 1, 2], [7, 8, 6, 5, 3, 4, 2, 1]]


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


class Field:
    """F_(q^2) = F_q[w]/(w^2+1) with the powers of a primitive element."""

    def __init__(self, q, k):
        assert prime(q) and q % 8 == 3
        self.q, self.m = q, (q - 3) // 8
        n = q * q - 1

        def mul(x, y):
            return (x[0] * y[1] + x[1] * y[0]) % q, (x[1] * y[1] - x[0] * y[0]) % q

        base = None
        for a in range(q):
            for b in range(q):
                if (a, b) == (0, 0):
                    continue
                table, y = [(0, 1)], (a, b)
                while y != (0, 1):
                    table.append(y)
                    y = mul(y, (a, b))
                if len(table) == n:
                    base = table
                    break
            if base:
                break
        e = k                       # another primitive element g^e, e = k mod 8
        while gcd(e, n) != 1:
            e += 8
        self.power = [base[e * i % n] for i in range(n)]
        self.period = 2 * (q + 1)   # number of half-lines, 16m+8
        self.half = q + 1           # index shift to the opposite half-line, 8m+4
        self.squares = {x * x % q for x in range(1, q)}
        self.nonsquares = set(range(1, q)) - self.squares
        self.chi = np.zeros(q, dtype=np.int64)
        for t in range(1, q):
            self.chi[t] = 1 if t in self.squares else -1
        self.E = [self.power[i::self.period] for i in range(self.period)]
        self.C = [self.power[i::8] for i in range(8)]
        self.star = np.ones((q, q), dtype=np.int64)
        self.star[0, 0] = 0

    def ind(self, points):
        out = np.zeros((self.q, self.q), dtype=np.int64)
        for a, b in points:
            assert out[a, b] == 0
            out[a, b] = 1
        return out

    def corr(self, ind_a, points_b):
        """Coefficients of A B^(-1): z -> #{(a,b) : a - b = z}."""
        out = np.zeros((self.q, self.q), dtype=np.int64)
        for a, b in points_b:
            out += np.roll(ind_a, (-a, -b), axis=(0, 1))
        return out

    def conv(self, ind_a, points_b):
        """Coefficients of A B: z -> #{(a,b) : a + b = z}."""
        out = np.zeros((self.q, self.q), dtype=np.int64)
        for a, b in points_b:
            out += np.roll(ind_a, (a, b), axis=(0, 1))
        return out

    def line(self, i):
        return self.E[i % self.period] + self.E[(i + self.half) % self.period]


def unit(q):
    out = np.zeros((q, q), dtype=np.int64)
    out[0, 0] = 1
    return out


def check_lemma1(F, report):
    """Lemma 1 (i)-(iii) for all half-lines; (iii) for all pairs of distinct lines."""
    q, m, per, half = F.q, F.m, F.period, F.half
    ind = [F.ind(E) for E in F.E]
    one = unit(q)
    for i in range(per):
        j = (i + half) % per
        assert (F.corr(ind[i], F.E[i]) == (4*m+1)*one + 2*m*(ind[i] + ind[j])).all()
        delta = F.corr(ind[i], F.E[j]) + F.corr(ind[j], F.E[i])
        assert (delta == (4*m+1) * (ind[i] + ind[j])).all()
    lines = [ind[i] + ind[(i + half) % per] for i in range(per)]
    pairs = 0
    for i in range(per):
        for j in range(per):
            c = F.corr(ind[i], F.line(j))
            delta = c + np.roll(c[::-1, ::-1], (1, 1), axis=(0, 1))   # z -> c(z)+c(-z)
            expected = F.star - lines[i] - lines[j]
            if (i - j) % half:
                assert (delta == expected).all()
                pairs += 1
            else:
                # The printed hypothesis is only "i != j"; on the same line it fails.
                assert not (delta == expected).all()
                if i != j:
                    report.add("Lemma 1 (iii) fails for j = i+8m+4 although i != j; "
                               "the hypothesis must be i != j (mod 8m+4)")
    return 2 * per + pairs


def x_sets(F):
    """X_1..X_8 read off the octic classes by (10), (17), (20), (21)."""
    q = F.q
    xs, xn = [set() for _ in range(8)], [set() for _ in range(8)]
    for idx in range(F.period):
        a, b = F.power[idx]
        if a:
            (xs if a in F.squares else xn)[idx % 8].add(b * pow(a, -1, q) % q)
        else:
            assert idx % 8 == (0 if b in F.squares else 4)    # (0,S) in C_0, (0,N) in C_4
    for c in range(4):                                         # (11), (18), (22), (23)
        assert xs[c + 4] == xn[c] and xn[c + 4] == xs[c]
    return {1: xs[0], 2: xn[0], 3: xs[1], 4: xn[1], 5: xs[2], 6: xn[2], 7: xs[3], 8: xn[3]}


def check_theorem1(F, X, report):
    q, m = F.q, F.m
    S, N = F.squares, F.nonsquares
    size = {i: len(X[i]) for i in X}
    x, y = size[5] - size[6], size[3] - size[4]
    assert size[1] == size[2] == m                                           # (2)
    assert size[3] + size[4] == size[7] + size[8] == size[5] + size[6] == 2*m + 1
    assert size[7] - size[8] == -y                                           # refines (3)
    assert x % 2 == 1 and y % 2 == 1 and x * x + 2 * y * y == q              # (1), [16], (25)
    assert {size[3], size[4]} == {size[7], size[8]} == {m + (1 + y)//2, m + (1 - y)//2}   # (3)
    assert {size[5], size[6]} == {m + (1 + x)//2, m + (1 - x)//2}                          # (4)
    union = set().union(*X.values())
    assert len(union) == q == sum(size.values())                             # (5)
    assert 0 not in X[1] | X[2] and not {1, q - 1} & (X[1] | X[2])           # (14) and after (19)
    assert all((-g) % q in X[2] for g in X[1])                               # before (13)

    # (6): V = M U, coefficient by coefficient in Z[F_q].
    def coefficients(A, B):
        out = [0] * q
        for a in A:
            for b in B:
                out[(a + b) % q] += 1
        return out

    V = []
    for i in range(1, 5):
        a, b = X[2*i - 1], X[2*i]
        an, bs, as_, bn = (coefficients(a, N), coefficients(b, S),
                           coefficients(a, S), coefficients(b, N))
        V.append([u + v for u, v in zip(an, bs)])
        V.append([u + v for u, v in zip(as_, bn)])
    for r in range(8):
        for j in range(1, 9):
            want = size[PRINTED_M[r][j - 1]] - (1 if r == 0 else 0)
            assert all(V[r][g] == want for g in X[j])

    # The explicit formulas (15), (16) and those for X_3, X_4, X_7, X_8.
    inv = lambda t: pow(t, -1, q)
    shift = lambda A, c: {(a + c) % q for a in A}
    f5 = {-inv(g) % q for g in (X[1] & N) | (X[2] & S)}
    f6 = {0} | {-inv(g) % q for g in (X[1] & S) | (X[2] & N)}
    f = lambda g: -inv(g - 1) * (g + 1) % q
    h = lambda g: inv(g + 1) * (g - 1) % q
    f3 = {q - 1} | {f(g) for g in (X[1] & shift(S, 1)) | (X[2] & shift(N, 1))}
    f4 = {f(g) for g in (X[1] & shift(N, 1)) | (X[2] & shift(S, 1))}
    f7 = {h(g) for g in (X[1] & shift(N, -1)) | (X[2] & shift(S, -1))}
    f8 = {1} | {h(g) for g in (X[1] & shift(S, -1)) | (X[2] & shift(N, -1))}
    assert (f5, f6) in ((X[5], X[6]), (X[6], X[5]))
    quad = (f3, f4, f7, f8)
    options = {"as printed": (3, 4, 7, 8), "(3,4)<->(7,8)": (7, 8, 3, 4),
               "3<->4, 7<->8": (4, 3, 8, 7), "(3,4)<->(8,7)": (8, 7, 4, 3)}
    matches = [name for name, o in options.items() if quad == tuple(X[i] for i in o)]
    assert matches
    # (w+1)^2 = 2w with 2 a non-square forces w into C_2 as soon as w+1 is in C_7, so the
    # normalisations (17)-(18) and (20)-(23) can never hold together.
    assert not ((f5, f6) == (X[5], X[6]) and quad == (X[3], X[4], X[7], X[8]))
    if quad == (X[3], X[4], X[7], X[8]):
        assert (f5, f6) == (X[6], X[5])
    return x, y, quad == (X[3], X[4], X[7], X[8])


def table_values(m, x, y, corrected):
    return {"00": m*m + m, "01": m*m + m - (y*y - 1)//4, "02": m*m - m + (y*y - 1)//2,
            "04": m*m + 3*m + 1, "10": m*m + (y*y - 1)//4,
            "12": m*m + m + (1 + 2*x*y + y*y)//4, "17": m*m + m + (1 - 2*x*y + y*y)//4,
            "20": m*m + (2*m if corrected else m) - (y*y - 1)//2}


def check_theorem3(F, x, y, report):
    """(29): C_i C_j for all 0 <= i <= j <= 7, against the printed table."""
    q, m = F.q, F.m
    ind = [F.ind(C) for C in F.C]
    one = unit(q)
    products = {}
    for i in range(8):
        for j in range(i, 8):
            products[i, j] = products[j, i] = F.conv(ind[i], F.C[j])

    def right_side(i, j, values, slot="17"):
        out = (2*m + 1) * (4*m + 1) * one * (1 if j - i == 4 else 0)
        for k in range(8):
            label = PRINTED_TABLE[j - i][k]
            out = out + values[slot if label == "07" else label] * ind[(i + k) % 8]
        return out

    def holds(values, slot="17"):
        return all((products[i, j] == right_side(i, j, values, slot)).all()
                   for i in range(8) for j in range(i, 8))

    good = table_values(m, x, y, corrected=True)
    assert holds(good)
    if not holds(table_values(m, x, y, corrected=False)):
        report.add("(29): the printed <2,0> = m^2+m-(y^2-1)/2 fails; "
                   "the correct value is m^2+2m-(y^2-1)/2")
    if not holds(table_values(m, -x, y, corrected=True)):
        report.add("(29): <1,2>, <1,7> hold with x = |X5|-|X6|, y = |X3|-|X4| "
                   "(signed) and fail with the opposite sign of xy")
    # The entry printed as <0,7> has no formula: recompute the table under other readings.
    if not holds(good, "01") and not holds(good, "10") and not holds(good, "12"):
        report.add("(29): the printed entry <0,7> (row 1, column 7) has no value; the table "
                   "holds when it is read as <1,7> and fails when it is read as <0,1>, "
                   "<1,0> or <1,2>")
    return products, ind


def check_lemma2(F, rng, samples):
    """(31) for random admissible (A, B) and several t."""
    q, m, per, half = F.q, F.m, F.period, F.half
    one = unit(q)
    ts = sorted({0, 4*m + 1, m, 3*m + 1} | {rng.randrange(4*m + 2) for _ in range(samples)})
    for t in ts:
        chosen = rng.sample(range(half), 4*m + 2 + t)            # distinct lines: (30)
        A = [l + half * rng.randrange(2) for l in chosen[:2*t + 1]]
        B = chosen[2*t + 1:]
        assert len(B) == 4*m + 1 - t
        C = [p for a in A for p in F.E[a]]
        Cbar = [p for a in A for p in F.E[(a + half) % per]]
        H = [p for b in B for p in F.line(b)]
        D = C + H
        ic, icbar, idd = F.ind(C), F.ind(Cbar), F.ind(D)
        left = F.corr(idd, D)
        right = (2*(4*m + 1 - t)*(4*m + 1)*one + ((4*m + 1)**2 - t*t)*F.star
                 - (4*m + 1 - t)*(ic + icbar) + F.corr(ic, C))
        assert (left == right).all()
    return len(ts)


def half_line_sums(F, index_sets):
    """z -> sum over the listed half-lines u of chi(det(u, z))."""
    q = F.q
    za, zb = np.meshgrid(np.arange(q), np.arange(q), indexing="ij")
    out = []
    for indices in index_sets:
        total = np.zeros((q, q), dtype=np.int64)
        for i in indices:
            a, b = F.power[i % F.period]
            total += F.chi[(a * zb - b * za) % q]
        out.append(total)
    return out


def check_blueprint_core(F):
    """Blueprint Lemma 8 with T_j = W_j / ((q-1)/2):
    T_0^2+..+T_3^2 = q and T_0T_1+T_1T_2+T_2T_3-T_3T_0 = 0 at every z != 0."""
    q = F.q
    T = half_line_sums(F, [range(j, F.period, 8) for j in range(8)])
    for j in range(4):
        assert (T[j + 4] == -T[j]).all()
    squares = sum(T[j] * T[j] for j in range(4))
    cyclic = T[0]*T[1] + T[1]*T[2] + T[2]*T[3] - T[3]*T[0]
    assert (squares == q * F.star).all() and (cyclic == 0).all()
    return T


def check_theorem6(F, products, ind, rng, first):
    """The sets (36), the printed Delta D_i, the Lean statement, the blueprint count."""
    q, m, per, half = F.q, F.m, F.period, F.half
    one = unit(q)
    A = [list(range(i, per, 8)) for i in range(4)]
    I = [a[:m] if first else rng.sample(a, m) for a in A]
    Ibar = [[i for i in a if i not in chosen] for a, chosen in zip(A, I)]
    lines = lambda idx: [p for i in idx for p in F.line(i)]
    half_parts = [[0, 1, 2], [3], [2, 3, 4], [5]]             # for D_0, D_1, D_2, D_3
    line_parts = [I[3], I[0] + Ibar[1] + I[2], I[1], Ibar[0] + I[2] + I[3]]
    D = [lines(lp) + [p for c in hp for p in F.C[c]] for hp, lp in zip(half_parts, line_parts)]
    indD = [F.ind(d) for d in D]

    # The three clauses of `XiaDifferenceSets`, literally.
    assert all(len(d) == q * ((q - 1) // 2) for d in D)
    multiplicity = sum(indD)
    assert (multiplicity % 2 == 0).all()
    auto = [F.corr(i, d) for i, d in zip(indD, D)]            # z -> #{x : x, x+z in D_i}
    for i in range(4):                                        # same count, Lean's orientation
        assert (auto[i] == np.roll(auto[i][::-1, ::-1], (1, 1), axis=(0, 1))).all()
    total = sum(auto)
    assert total[0, 0] == 4 * q * ((q - 1) // 2)
    assert (total + (q*(q - 2) - total[0, 0]) * one == q * (q - 2)).all()

    # The four printed formulas in the proof of Theorem 6.
    delta = lambda cs: sum(products[i, (j + 4) % 8] for i in cs for j in cs)
    K = F.star
    assert (auto[0] == 2*m*(4*m+1)*one + m*(7*m+1)*K + m*(ind[3]+ind[7]) + delta([0, 1, 2])).all()
    assert (auto[2] == 2*m*(4*m+1)*one + m*(7*m+1)*K + m*(ind[1]+ind[5]) + delta([2, 3, 4])).all()
    assert (auto[1] == 2*(3*m+1)*(4*m+1)*one + (3*m+1)*(5*m+1)*K
            - (3*m+1)*(ind[3]+ind[7]) + delta([3])).all()
    assert (auto[3] == 2*(3*m+1)*(4*m+1)*one + (3*m+1)*(5*m+1)*K
            - (3*m+1)*(ind[1]+ind[5]) + delta([5])).all()

    # Blueprint Lemma 4: 4 N_D(z) = q^2 - 2q - q [exactly one half of F z in D] + Delta_D(z)^2.
    half_indices = [[i for c in hp for i in range(c, per, 8)] for hp in half_parts]
    Delta = half_line_sums(F, half_indices)
    single_total = np.zeros((q, q), dtype=np.int64)
    za, zb = np.meshgrid(np.arange(q), np.arange(q), indexing="ij")
    for i in range(4):
        # Lemma 4 / Lemma 12: the character sum over all of D_i is ((q-1)/2) * Delta_i,
        # with Delta_i computed from the unpaired half-lines only.
        full = np.zeros((q, q), dtype=np.int64)
        for a, b in D[i]:
            full += F.chi[(a * zb - b * za) % q]
        assert (full == ((q - 1) // 2) * Delta[i]).all()
        negative = np.roll(indD[i][::-1, ::-1], (1, 1), axis=(0, 1))     # z -> [-z in D_i]
        single = (indD[i] + negative == 1).astype(np.int64)
        single_total += single
        formula = q*q - 2*q - q*single + Delta[i]*Delta[i]
        assert ((4*auto[i] - formula) * K == 0).all()
    assert (single_total == 2 * K).all()                                   # blueprint Lemma 11 (ii)
    assert (sum(d * d for d in Delta) == 2 * q * K).all()                  # sum of d_i^2 = 2q


def check_lean_construction(q, rng):
    """The sets exactly as `HadamardXiaSets.sets` builds them: coordinates (re, im) of
    F_q[i], octic index kappa from x^e = zeta^kappa with zeta = (1+i)^e, e = (q^2-1)/8,
    and an arbitrary choice of m lines in each class of lines."""
    m, e = (q - 3) // 8, (q * q - 1) // 8

    def mul(x, y):
        return (x[0] * y[0] - x[1] * y[1]) % q, (x[0] * y[1] + x[1] * y[0]) % q

    def power(x, n):
        out = (1, 0)
        while n:
            if n & 1:
                out = mul(out, x)
            x, n = mul(x, x), n >> 1
        return out

    zeta = power((1, 1), e)
    roots = [power(zeta, j) for j in range(8)]
    assert roots[4] == (q - 1, 0) and len(set(roots)) == 8
    points = [(a, b) for a in range(q) for b in range(q) if (a, b) != (0, 0)]
    kappa = {x: roots.index(power(x, e)) for x in points}
    assert kappa[(1, 1)] == 1
    cls = [[x for x in points if kappa[x] == j] for j in range(8)]
    assert all(len(c) == e for c in cls)
    line = lambda x: frozenset((c * x[0] % q, c * x[1] % q) for c in range(1, q))
    H, rest = [], []
    for j in range(4):
        lines = sorted({line(x) for x in cls[j]}, key=sorted)
        assert len(lines) == 2 * m + 1 and all(kappa[x] in (j, j + 4) for l in lines for x in l)
        chosen = set(rng.sample(range(len(lines)), m))
        H.append([x for t in sorted(chosen) for x in lines[t]])
        rest.append([x for t in range(len(lines)) if t not in chosen for x in lines[t]])
    D = [H[3] + cls[0] + cls[1] + cls[2], H[0] + rest[1] + H[2] + cls[3],
         H[1] + cls[2] + cls[3] + cls[4], rest[0] + H[2] + H[3] + cls[5]]
    total = np.zeros((q, q), dtype=np.int64)
    multiplicity = np.zeros((q, q), dtype=np.int64)
    for d in D:
        assert len(d) == len(set(d)) == q * ((q - 1) // 2)
        ind = np.zeros((q, q), dtype=np.int64)
        for a, b in d:
            ind[a, b] = 1
        multiplicity += ind
        for a, b in d:                       # s -> #{x : x in D, x + s in D}
            total += np.roll(ind, (-a, -b), axis=(0, 1))
    assert (multiplicity % 2 == 0).all()
    total[0, 0] = q * (q - 2)
    assert (total == q * (q - 2)).all()


def check_example2(report):
    """The classes printed in Example 2 (q = 11), multiplied directly."""
    q = 11
    F = Field(q, 1)
    S, N = sorted(F.squares), sorted(F.nonsquares)
    half = lambda side, g: [(eta, g * eta % q) for eta in side]
    zero = lambda side: [(0, b) for b in side]
    printed = [zero(S) + half(S, 6) + half(N, 10), half(S, 0) + half(S, 1) + half(N, 9),
               half(N, 2) + half(N, 3) + half(N, 8), half(S, 7) + half(N, 4) + half(N, 5),
               zero(N) + half(N, 6) + half(S, 10), half(N, 0) + half(N, 1) + half(S, 9),
               half(S, 2) + half(S, 3) + half(S, 8), half(N, 7) + half(S, 4) + half(S, 5)]
    # The paper notes that these are generalized classes, not cyclotomic ones.
    assert not any(all(set(printed[j]) == set(Field(q, k).C[j]) for j in range(8))
                   for k in (1, 3, 5, 7))
    assert sorted(p for c in printed for p in c) == sorted(F.power)
    ind = [F.ind(c) for c in printed]
    one = unit(q)

    def holds(values):
        for i in range(8):
            for j in range(i, 8):
                right = 15 * one * (1 if j - i == 4 else 0)
                for k in range(8):
                    label = PRINTED_TABLE[j - i][k]
                    right = right + values["17" if label == "07" else label] * ind[(i + k) % 8]
                if (F.conv(ind[i], printed[j]) != right).any():
                    return False
        return True

    # X5 = {} and X6 = {2,3,8}, X3 = {0,1} and X4 = {9}: x = -3, y = 1, m = 1.
    assert holds(table_values(1, -3, 1, corrected=True))
    example = {"00": 2, "01": 2, "02": 0, "04": 5, "10": 1, "17": 1, "12": 4, "20": 3}
    assert example == table_values(1, 3, 1, corrected=True)
    if not holds(example):
        report.add("Example 2 (q = 11): its classes satisfy the corrected (29) with "
                   "x = |X5|-|X6| = -3, i.e. <1,2> = 1 and <1,7> = 4; the values printed "
                   "there, <1,2> = 4 and <1,7> = 1 (x = 3), do not fit its own classes")


def run(q, rng):
    report, quad_labels, checked = set(), [], 0
    lemma1 = check_lemma1(Field(q, 1), report)
    lemma2 = 0
    for k in (1, 3, 5, 7):
        F = Field(q, k)
        X = x_sets(F)
        x, y, quad_exact = check_theorem1(F, X, report)
        if quad_exact:
            quad_labels.append(k)
        products, ind = check_theorem3(F, x, y, report)
        check_blueprint_core(F)
        lemma2 += check_lemma2(F, rng, 2)
        check_theorem6(F, products, ind, rng, first=True)
        check_theorem6(F, products, ind, rng, first=False)
        checked += 1
    for _ in range(2):
        check_lean_construction(q, rng)
    if q == 11:
        check_example2(report)
    F = Field(q, 1)
    size = {i: len(v) for i, v in x_sets(F).items()}
    print(f"q={q} m={F.m}: |X_i|={[size[i] for i in range(1, 9)]}, "
          f"x={size[5]-size[6]}, y={size[3]-size[4]}; Lemma 1: {lemma1} identities; "
          f"Lemma 2: {lemma2} random (A,B); Theorems 1, 3, 6 and the Lean clauses: "
          f"{checked}/4 labellings and the Lean construction; printed X_3, X_4, X_7, X_8 exact (and then X_5, X_6 "
          f"exchanged) for k in {quad_labels}")
    return report


def main():
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 83
    rng = random.Random(20261127)
    reports = {}
    for q in range(3, bound + 1, 8):
        if prime(q):
            reports[q] = run(q, rng)
    print()
    print("Corrections to the printed statements (each one detected by a failing check):")
    for line in sorted(set().union(*reports.values())):
        where = [q for q, r in reports.items() if line in r]
        print(f"  - {line}  [seen at q in {where}]")
    print("Labelling: every identity above holds for all four labellings k in {1,3,5,7} of")
    print("  the octic classes once X_1..X_8 are read off the classes by (10), (17), (20), (21)")
    print("  and x := |X5|-|X6|, y := |X3|-|X4| = |X8|-|X7| are taken with these signs.")
    print("  The closed formulas (15), (16) and those for X_3, X_4, X_7, X_8 hold only up to")
    print("  the swaps X5<->X6 and (X3,X4,X7,X8) -> (X7,X8,X3,X4), (X4,X3,X8,X7), (X8,X7,X4,X3);")
    print("  in no labelling do all six hold as printed: whenever the formulas for X_3, X_4,")
    print("  X_7, X_8 are exact, (15) gives X_6 and (16) gives X_5.")
    print("ALL CHECKS PASSED for q in", list(reports))


if __name__ == "__main__":
    main()
