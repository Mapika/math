"""Regenerate the packed cyclic joined-array certificates on standard output.

Each generated theorem proves existence directly from its stored words and
orbit representatives. Python is only needed when changing or inspecting the input masks.
"""
from math import gcd, prod

from hadamard_mask_orbit import certificate, orbit_cover
from hadamard_mod_128_joined import CERTIFICATES, DUAL_GROUPS, SINGER, factors, orbit_words, orient


def cyclic_side(spec):
    fields, indices, masks, residues = spec
    # A field with index one distinguishes only zero from nonzero, so we may
    # try a cyclic group of the same size and verify its correlations directly.
    if any(len(factors(q)) != 1 or (q != factors(q)[0] and i != 1)
           for q, i in zip(fields, indices, strict=True)):
        return None
    assert all(gcd(q, prod(fields[:j])) == 1 for j, q in enumerate(fields))
    length = prod(fields)
    lookup = []
    for t in range(length):
        index = 0
        for q in fields:
            index = index*q + t % q
        lookup.append(index)
    _, raw = orbit_words(fields, indices, masks)
    words = [sum(((b >> i) & 1) << t for t, i in enumerate(lookup)) for b in raw]
    return length, tuple(orient(words, length, residues))


def pair(order):
    if order in DUAL_GROUPS:
        return tuple(cyclic_side(spec) for spec in DUAL_GROUPS[order])
    fields, indices, masks, residues, v, names, totals = CERTIFICATES[order]
    sets = {'one': (), 'point': (0,), 'squares': {i*i % v for i in range(1, v)},
            'singer': SINGER.get(v, ())}
    right = [sum(1 << i for i in sets[name]) for name in names]
    return cyclic_side((fields, indices, masks, residues)), (v, tuple(orient(right, v, totals)))


def verify(n, words, opposite):
    for shift in range(1, n):
        distance = 0
        for w in words:
            rotated = (w >> shift) | ((w << (n-shift)) & ((1 << n)-1))
            distance += (w ^ rotated).bit_count()
        assert (4*(n+opposite) - 2*distance) % 128 == 0


def emit():
    print("""import Unsolved.Papers.HadamardJoinedMasks

/-!
STATUS: PARTIAL

# Thirteen explicit joined matrices modulo 128

Each word stores the negative positions of a cyclic sequence. A multiplier
orbit certificate verifies its autocorrelations. Construction also
checks the sixteen cross-block products. The companion script
`search/Wiki2/hadamard_mod_128_joined_lean.py` regenerates the literals.
-/

namespace HadamardMod128JoinedSeeds
open HadamardJoinedMasks HadamardModular
set_option maxRecDepth 100000
set_option maxHeartbeats 0
""")
    known_words = {}
    seen_valid = {}
    for order in sorted(CERTIFICATES.keys() | DUAL_GROUPS.keys()):
        left, right = pair(order)
        if left is None or right is None:
            continue
        u, v = left[0], right[0]
        assert 4*(u+v) == order
        for (n, words), opposite in ((left, v), (right, u)):
            verify(n, words, opposite)
            if n in known_words:
                assert known_words[n] == words
                previous = seen_valid[n]
                assert (4*(previous-opposite)) % 128 == 0
                print(f"private theorem c{n}_{opposite} : valid {n} {opposite} w{n} := by")
                print(f"  intro s hs\n  have h := c{n}_{previous} s hs")
                print(f"  change ((∑ k, HadamardMaskCheck.autocorr {n} (w{n} k) s) + 4*{opposite}) % 128 = 0")
                print("  omega\n")
                continue
            known_words[n] = words
            seen_valid[n] = opposite
            print(f"private def w{n} : Fin 4 → ℕ :=")
            print("  ![" + ",\n    ".join(hex(w) for w in words) + "]\n")
            gen, inv, _, _, reps = certificate(n, words)
            print(f"private theorem c{n}_{opposite} : valid {n} {opposite} w{n} :=")
            if gen == 1:
                print("  by decide +kernel\n")
                continue
            cycles = ", ".join(f"({r},{period})" for r, period in orbit_cover(n, gen, reps))
            print(f"  valid_of_cover {n} {opposite} w{n} {gen} {inv}")
            print(f"    [{cycles}]")
            print("    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n")
        print(f"theorem order{order} : HasMH 128 {order} :=")
        print(f"  construct w{u} w{v} c{u}_{v} c{v}_{u} (by decide +kernel)\n")
        print(f"#print axioms order{order}\n")
    print("end HadamardMod128JoinedSeeds")


if __name__ == '__main__':
    emit()
