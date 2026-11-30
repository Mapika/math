"""Verify and regenerate additional joined modulus-128 sign matrices.

Run this module on its own to print the Lean module. Each record specifies
the field sizes and class indices, four class masks, left row sums, cyclic
right size, four negative sets, and right row sums, in that order.
The right sets are empty (c), point (p), quadratic residues (q), or the
cyclic difference set of size 31 in the group of order 156 (s).
"""
from math import gcd, prod

from hadamard_mask_orbit import certificate, orbit_cover
from hadamard_mod_128_joined import SINGER, factors, orbit_words, orient, quaternion_rows, translated
from hadamard_mod_128_joined_lean import cyclic_side, verify

RECORDS = {
    1740: ((3, 3, 31), (1, 1, 1), (52, 107, 31, 63), (99, 37, 97, 37), 156, 'cpss', (28, 94, 26, 94)),
    2108: ((8, 53), (1, 4), (9, 508, 4, 8), (114, 14, 14, 12), 103, 'pqqq', (101, 1, 1, 127)),
    2772: ((2, 103), (1, 2), (30, 28, 30, 24), (126, 26, 0, 26), 487, 'cpqq', (101, 1, 103, 1)),
    3132: ((8, 53), (1, 4), (9, 508, 4, 8), (114, 14, 14, 12), 359, 'pqqq', (101, 1, 1, 127)),
    3676: ((4, 107), (1, 2), (30, 2, 28, 31), (62, 64, 86, 86), 491, 'cpqq', (105, 107, 1, 1)),
    3796: ((2, 103), (1, 2), (30, 28, 30, 24), (126, 26, 0, 26), 743, 'cpqq', (101, 1, 103, 1)),
    4068: ((2, 293), (1, 4), (313, 456, 474, 504), (126, 18, 0, 18), 431, 'cpqq', (45, 1, 47, 1)),
    4436: ((2, 71), (1, 2), (16, 24, 24, 24), (126, 2, 2, 56), 967, 'pppq', (1, 69, 69, 59)),
    4572: ((8, 53), (1, 4), (511, 510, 13, 511), (90, 90, 90, 12), 719, 'pppq', (77, 77, 77, 127)),
    4964: ((2, 3, 43), (1, 1, 2), (1344, 2012, 1280, 1212), (42, 42, 86, 0), 983, 'pppq', (85, 85, 1, 43)),
    4980: ((2, 11, 53), (1, 1, 2), (192, 2046, 64, 192), (38, 38, 38, 88), 79, 'pqqq', (1, 1, 1, 51)),
    5196: ((3, 3, 127), (1, 1, 1), (52, 107, 31, 63), (3, 5, 1, 5), 156, 'cpss', (28, 94, 26, 94)),
    5300: ((2, 13, 23), (1, 1, 2), (128, 192, 2046, 0), (64, 42, 42, 62), 727, 'cpqq', (87, 1, 1, 85)),
    5964: ((4, 5, 71), (1, 1, 2), (2047, 2046, 2044, 2044), (126, 126, 60, 118), 71, 'ccpq', (71, 71, 69, 127)),
    5980: ((4, 3, 107), (1, 1, 2), (1318, 1461, 1982, 1275), (118, 118, 38, 120), 211, 'cppq', (81, 81, 1, 83)),
    6108: ((8, 53), (1, 4), (511, 510, 13, 511), (90, 90, 90, 12), 1103, 'pppq', (77, 77, 77, 127)),
    6372: ((2, 5, 11), (1, 1, 2), (1688, 1689, 195, 1429), (58, 122, 58, 68), 1483, 'cqqq', (1, 1, 1, 75)),
    6500: ((2, 3, 43), (1, 1, 2), (1344, 2012, 1280, 1212), (42, 42, 86, 0), 1367, 'pppq', (85, 85, 1, 43)),
    6612: ((2, 103), (1, 2), (30, 28, 30, 24), (26, 126, 0, 26), 1447, 'cpqq', (1, 37, 39, 1)),
    6756: ((2, 5, 109), (1, 1, 2), (2047, 192, 64, 128), (106, 42, 86, 64), 599, 'pppq', (85, 85, 1, 43)),
    6892: ((4, 3, 103), (1, 1, 2), (2047, 2044, 2, 0), (84, 46, 18, 6), 487, 'ccpq', (103, 1, 101, 25)),
    6996: ((2, 71), (1, 2), (16, 24, 24, 24), (126, 2, 2, 56), 1607, 'pppq', (1, 69, 69, 59)),
    7004: ((4, 43), (1, 2), (30, 21, 28, 28), (86, 126, 0, 86), 1579, 'cpqq', (1, 41, 43, 1)),
    7108: ((2, 11, 59), (1, 1, 2), (1458, 1979, 192, 1731), (0, 34, 98, 62), 479, 'cpqq', (95, 1, 1, 93)),
    7140: ((2, 11, 37), (1, 2, 1), (1812, 1814, 1619, 650), (122, 58, 122, 4), 971, 'cqqq', (1, 1, 1, 75)),
    7380: ((2, 167), (1, 2), (30, 28, 30, 24), (126, 90, 0, 90), 1511, 'cpqq', (101, 1, 103, 1)),
}


def lean_vector(values):
    return "![" + ", ".join(map(str, values)) + "]"


def cyclic_certificate(n, words, opposite, seen):
    """Check every cyclic shift; export the shorter multiplier-orbit proof."""
    verify(n, words, opposite)
    key = n, tuple(words)
    if key in seen:
        name, previous = seen[key]
        assert (previous - opposite) % 32 == 0
        if previous == opposite:
            return name, f"cert_{name}"
        proof = f"cert_{name}_{opposite}"
        print(f"private theorem {proof} : valid {n} {opposite} {name} := by")
        print(f"  intro s hs\n  have h := cert_{name} s hs")
        print(f"  change ((∑ k, HadamardMaskCheck.autocorr {n} ({name} k) s) + 4*{opposite}) % 128 = 0")
        print("  omega\n")
        return name, proof
    name = f"words{n}_{opposite}"
    seen[key] = name, opposite
    print(f"private def {name} : Fin 4 → ℕ :=\n  " + lean_vector(map(hex, words)) + "\n")
    print(f"private theorem cert_{name} : valid {n} {opposite} {name} :=")
    gen, inv, _, _, reps = certificate(n, words)
    if gen == 1:
        print("  by decide +kernel\n")
    else:
        cycles = ", ".join(f"({r},{d})" for r, d in orbit_cover(n, gen, reps))
        print(f"  valid_of_cover {n} {opposite} {name} {gen} {inv} [{cycles}]")
        print("    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n")
    return name, f"cert_{name}"


def product_certificate(fields, indices, masks, sums, opposite):
    """Repeated factors of three use a 3 by 3 table of cyclic slices."""
    assert fields[:2] == (3, 3) and len(fields) == 3 and indices == (1, 1, 1)
    p = fields[-1]
    n = prod(fields)
    axes, words = orbit_words(fields, indices, masks)
    words = orient(words, n, sums)
    shifts = [translated(axes, mask) for mask in words]
    for shift in range(1, n):
        diff = sum((mask ^ row[shift]).bit_count() for mask, row in zip(words, shifts, strict=True))
        assert (4*(n+opposite)-2*diff) % 128 == 0
    slabs = []
    for word in words:
        at = [(word >> (i*p)) % (1 << p) for i in range(9)]
        slabs.append(lean_vector(lean_vector(map(hex, at[i:i+3])) for i in range(0, 9, 3)))
    print(f"private def slices{n} (k : Fin 4) (x : Fin 3 × Fin 3) : ℕ :=")
    print("  " + lean_vector(slabs) + " k x.1 x.2\n")
    gen = next(g for g in range(2, p) if all(pow(g, (p-1)//q, p) != 1 for q in factors(p-1)))
    f = f"(fun k => HadamardProductMasks.signs (m:=128) (n:={p}) (slices{n} k))"
    print(f"private theorem corr{n} : HadamardJoinedArrays.compensates {f} {opposite} :=")
    print(f"  HadamardMod128ProductJoined.check_slices slices{n} {gen} {pow(gen,-1,p)} [(1,{p-1})]")
    print("    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n")
    return f, f"corr{n}"


def emit():
    print("""import Unsolved.Papers.HadamardMod128ProductJoined

/-!
STATUS: PARTIAL

# Joined sign matrices for additional orders modulo 128

The cyclic words encode negative positions. At orders 1740 and 5196,
the first group is a product of two cyclic groups of order three and
a cyclic prime-order group. The companion script
`search/Wiki2/hadamard_mod_128_census_joined.py` verifies all shifts
and regenerates the Lean certificates.
-/

namespace HadamardMod128CensusJoined
open HadamardModular HadamardJoinedMasks
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
""")
    seen = {}
    for order, (fields, indices, masks, left_sums, v, names, right_sums) in RECORDS.items():
        u = prod(fields)
        assert order == 4*(u+v)
        h, left, right = map(quaternion_rows, ((1, 1, 1, 1), left_sums, right_sums))
        assert all(sum(left[i][k]*h[j][k] + h[i][k]*right[j][k] for k in range(4)) % 128 == 0
                   for i in range(4) for j in range(4))
        sets = {'c': (), 'p': (0,), 'q': {i*i % v for i in range(1, v)}, 's': SINGER.get(v, ())}
        right_words = orient([sum(1 << i for i in sets[k]) for k in names], v, right_sums)
        right, right_corr = cyclic_certificate(v, right_words, u, seen)
        if all(gcd(q, prod(fields[:j])) == 1 for j, q in enumerate(fields)):
            _, words = cyclic_side((fields, indices, masks, left_sums))
            left, left_corr = cyclic_certificate(u, words, v, seen)
            print(f"theorem order{order} : HasMH 128 {order} :=")
            print(f"  construct {left} {right} {left_corr} {right_corr} (by decide +kernel)\n")
        else:
            left, left_corr = product_certificate(fields, indices, masks, left_sums, v)
            print(f"theorem order{order} : HasMH 128 {order} :=")
            print(f"  construct_with_right_cyclic {left} {right} {lean_vector(left_sums)}")
            print(f"    (by simp) (fun k => HadamardProductMasks.isSign (slices{u} k)) {left_corr} {right_corr}")
            print("    (by simp_rw [HadamardProductMasks.sum_eq]; decide +kernel) (by decide +kernel)\n")
    print(f"def orders : List ℕ := {list(RECORDS)}\n")
    print("theorem certified (n : ℕ) (hn : n ∈ orders) : HasMH 128 n := by")
    print("  simp only [orders, List.mem_cons, List.not_mem_nil, or_false] at hn")
    print("  rcases hn with " + " | ".join(["rfl"]*len(RECORDS)))
    for n in RECORDS:
        print(f"  · exact order{n}")
    print("\n#print axioms certified\n\nend HadamardMod128CensusJoined")


if __name__ == "__main__":
    emit()
