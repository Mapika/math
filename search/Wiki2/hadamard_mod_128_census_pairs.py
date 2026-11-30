"""Check the remaining pairs of cyclic arrays in the all-order proof.

Run this script to regenerate HadamardMod128CensusPairs.lean. Each side
records its length, a unit multiplier and four orbit masks. Include zero
as the first orbit, and take the least unused residue to start each next
orbit. A set bit selects the negative sign on the entire orbit.

The Singer sets used for orders 1916 and 7252 are the cyclic (307,18,1)
and (57,8,1) entries in Dan Gordon's La Jolla difference-set repository:
https://github.com/dmgordo/difference-sets . Both are checked from bits here.
"""
from math import gcd

from hadamard_mod_128_census_joined import cyclic_certificate
from hadamard_mod_128_joined import quaternion_rows


RECORDS = {
    1132: ((39, 29, (563, 767, 758, 655)), (244, 23, (4699, 25104, 25396, 3200))),
    1268: ((106, 13, (513, 948, 756, 671)), (211, 5, (116, 108, 90, 31))),
    1604: ((165, 38, (15505, 25888, 16095, 25558)), (236, 3, (102, 511, 487, 36))),
    1636: ((248, 35, (712502966, 4362076417, 5292554718, 27394080768)), (161, 2, (147, 188, 321, 376))),
    1732: ((140, 23, (1757312, 1145855, 1816199, 1832583)), (293, 16, (3, 5, 1, 30))),
    1772: ((124, 35, (120326, 89744, 334982, 368105)), (319, 4, (20, 6, 20, 224))),
    1916: ((172, 11, (1772098, 129652, 1544249, 106640)), (307, 1, (107057252956926873241598797413282256682855857627866114998133538297346780599198319736307551954, 0, 1, 244189685720189558816066550344295503311063505846983563722432181652857579632465103546690306044))),
    2036: ((168, 11, (192645251607, 194518701600, 174392689431, 542965590729)), (341, 9, (18874880, 13053512, 29850747, 5940621))),
    2228: ((258, 17, (554, 65, 3822, 3551)), (299, 2, (23, 0, 9, 31))),
    2292: ((211, 19, (4699, 32446, 28654, 12962)), (362, 11, (5, 18, 18, 16))),
    2628: ((73, 7, (2, 4, 8, 15)), (584, 7, (524288, 128, 4096, 528513))),
    2636: ((124, 35, (541472, 1555961, 1834630, 1179649)), (535, 4, (54, 52, 499, 84))),
    3436: ((42, 11, (4087, 3331, 584, 1608)), (817, 9, (28065, 8876, 16991, 98305))),
    3524: ((550, 3, (5184508955, 14998822654, 9630113535, 15959684379)), (331, 22, (87, 54, 118, 118))),
    3684: ((104, 3, (22478334, 31786499, 29181730, 28255831)), (817, 9, (81836, 82526, 102156, 19795))),
    4732: ((1002, 11, (114, 434, 4048, 4013)), (181, 3, (23, 15, 24, 13))),
    4860: ((792, 47, (469795859384379076, 5676152469572220670, 9041655093137573889, 437139778524283136)), (423, 2, (110, 1, 464, 7))),
    5212: ((321, 11, (38, 62, 47, 54)), (982, 5, (50, 62, 47, 54))),
    5364: ((617, 4, (374, 46, 415, 60)), (724, 11, (64, 1967, 65, 1967))),
    5492: ((106, 7, (10, 10, 8, 5)), (1267, 12, (320, 320, 256, 257))),
    5956: ((132, 47, (937868, 1920900, 11716, 179711)), (1357, 3, (396, 156, 510, 152))),
    5972: ((412, 23, (1824192, 1593864, 1996717, 54545)), (1081, 2, (340, 350, 83, 416))),
    6140: ((38, 7, (1035, 3571, 2053, 6553)), (1497, 22, (374, 84, 511, 188))),
    6596: ((172, 11, (98164, 2068651, 1196036, 540642)), (1477, 2, (1022, 603, 603, 851))),
    6636: ((1112, 55, (33068957763, 1128509695, 814759937, 32225903025)), (547, 4, (2, 2, 0, 2))),
    7252: ((1756, 7, (506806, 264952, 1627641, 357870)), (57, 7, (1048611, 0, 1048611, 1048540))),
}


def decode(length, multiplier, codes):
    assert gcd(length, multiplier) == 1
    unused = set(range(length))
    orbits = []
    while unused:
        start = min(unused)
        point = start
        block = 0
        while point in unused:
            unused.remove(point)
            block |= 1 << point
            point = point * multiplier % length
        assert point == start
        orbits.append(block)
    assert len(codes) == 4 and all(code.bit_length() <= len(orbits) for code in codes)
    return tuple(sum(block for i, block in enumerate(orbits) if code & (1 << i))
                 for code in codes)


def emit():
    print("""import Unsolved.Papers.HadamardJoinedMasks

/-!
STATUS: PARTIAL

# Paired cyclic arrays replacing ordinary Hadamard inputs

These are explicit joins of two cyclic four-block arrays of total order
four times the sum of their lengths. Their row sums and autocorrelations
are checked from the sign words. The source data and independent replay are
in `search/Wiki2/hadamard_mod_128_census_pairs.py`.
-/

namespace HadamardMod128CensusPairs
open HadamardModular HadamardJoinedMasks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
""")
    connector = quaternion_rows((1, 1, 1, 1))
    seen = {}
    for order, (left, right) in RECORDS.items():
        u, v = left[0], right[0]
        assert order == 4*(u+v)
        a, b = decode(*left), decode(*right)
        first = quaternion_rows(tuple(u-2*w.bit_count() for w in a))
        second = quaternion_rows(tuple(v-2*w.bit_count() for w in b))
        assert all(sum(first[i][k]*connector[j][k] + connector[i][k]*second[j][k]
                       for k in range(4)) % 128 == 0 for i in range(4) for j in range(4))
        wa, ca = cyclic_certificate(u, a, v, seen)
        wb, cb = cyclic_certificate(v, b, u, seen)
        print(f"private theorem order{order} : HasMH 128 {order} :=")
        print(f"  construct {wa} {wb} {ca} {cb} (by decide +kernel)\n")
    print(f"def orders : List ℕ := {list(RECORDS)}\n")
    print("theorem certified (n : ℕ) (hn : n ∈ orders) : HasMH 128 n := by")
    print("  simp only [orders, List.mem_cons, List.not_mem_nil, or_false] at hn")
    print("  rcases hn with " + " | ".join(["rfl"]*len(RECORDS)))
    for n in RECORDS:
        print(f"  · exact order{n}")
    print("\n#print axioms certified\n\nend HadamardMod128CensusPairs")


if __name__ == '__main__':
    emit()
