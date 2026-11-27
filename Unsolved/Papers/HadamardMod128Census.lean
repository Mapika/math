import Unsolved.Papers.HadamardMaskOrbitSets
import Unsolved.Papers.HadamardJoinedMasks

/-!
# Modular alternatives to ordinary Hadamard census inputs

These modulus-128 Goethals–Seidel arrays have zero or four border rows.
A meet-in-the-middle search found their sign words among unions of unit
orbits. Each row of data
specifies a unit and its inverse, a list of (representative, length)
pairs partitioning the nonzero shifts, and four binary selection codes.
A bordered array also specifies its four corner signs and includes the
singleton zero orbit in its word codes.
The kernel constructs the masks from those codes and proves the required
modular Gram identity.
-/

namespace HadamardMod128Census
open HadamardMaskOrbit HadamardModular
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Decode the words of a bordered array, assigning bit zero to the zero position. -/
def words {n : ℕ} [NeZero n] (g : Fin n) (l : List (Fin n × ℕ))
    (codes : Fin 4 → ℕ) : Fin 4 → ℕ := fun k => fromOrbits g ((0,1)::l) (codes k)

/-- A modulus-128 array with four border rows, from codes on complete orbits. -/
theorem with_border {n : ℕ} [NeZero n] (g h : Fin n) (l : List (Fin n × ℕ))
    (codes corner : Fin 4 → ℕ) (gh : g*h=1) (cycles : ∀ p ∈ l, g^p.2*p.1 = p.1)
    (coverage : covered g l = 2^n-1) (scores : ∀ p ∈ l, let a := words g l codes
      fourScore n (a 0) (a 1) (a 2) (a 3) p.1.val % 128 = 124)
    (cross : HadamardJoinedMasks.compatible n 1 (words g l codes) corner) :
    HasMH 128 (4*(n+1)) := by
  let a := words g l codes
  have all_return : ∀ p ∈ (0,1)::l, g^p.2*p.1 = p.1 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hs
    · simp
    · exact cycles p hs
  have fixed (k : Fin 4) (i : Fin n) : (a k).testBit (g*i).val = (a k).testBit i.val :=
    fromOrbits_fixed g h gh _ all_return (codes k) i
  apply HadamardJoinedMasks.construct a corner _ _ cross
  · apply HadamardJoinedMasks.valid_of_cover n 1 a g h l gh _ coverage
    · exact scores
    · intro i
      exact ⟨fixed 0 i, fixed 1 i, fixed 2 i, fixed 3 i⟩
  · intro s hs
    exact (hs (Subsingleton.elim _ _)).elim

private def group1 : List ℕ := [156, 292, 356, 372, 412, 436, 476, 596, 604, 612, 716, 732]

private theorem certified1 (n : ℕ) (hn : n ∈ group1) : HasMH 128 n := by
  simp only [group1, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasMH_of_orbits (n := 39) 128 4 10
      [(1, 6), (2, 6), (3, 6), (6, 6), (7, 6), (13, 1), (14, 6), (26, 1)]
      49 2 49 48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 73) 128 2 37
      [(1, 9), (3, 9), (5, 9), (9, 9), (11, 9), (13, 9), (17, 9), (25, 9)]
      57 62 39 53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 89) 128 11 81
      [(1, 22), (3, 22), (5, 22), (13, 22)]
      5 7 13 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 93) 128 7 40
      [(1, 15), (2, 15), (3, 15), (9, 15), (11, 15), (13, 15), (31, 1), (62, 1)]
      123 108 126 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 103) 128 3 69
      [(1, 34), (2, 34), (4, 34)]
      7 6 5 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 109) 128 3 73
      [(1, 27), (2, 27), (4, 27), (8, 27)]
      7 6 15 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 119) 128 2 60
      [(1, 24), (3, 24), (7, 8), (11, 24), (13, 24), (17, 3), (21, 8), (51, 3)]
      109 96 255 36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 149) 128 5 30
      [(1, 37), (2, 37), (3, 37), (4, 37)]
      7 0 7 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 151) 128 2 76
      [(1, 15), (3, 15), (5, 15), (7, 15), (11, 15), (15, 15), (17, 15), (23, 15), (35, 15), (37, 15)]
      243 125 415 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 153) 128 2 77
      [(1, 24), (3, 8), (5, 24), (9, 8), (11, 24), (15, 8), (17, 6), (19, 24), (27, 8), (33, 8), (51, 2), (57, 8)]
      1094 296 2615 300 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact with_border (n := 178) 11 81
      [(1, 22), (2, 22), (3, 22), (5, 22), (6, 22), (10, 22), (13, 22), (26, 22), (89, 1)]
      ![356, 880, 598, 620] ![0, 1, 1, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 183) 128 56 134
      [(1, 30), (2, 30), (3, 15), (4, 30), (6, 15), (8, 30), (9, 15), (18, 15), (61, 2)]
      209 214 388 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def group2 : List ℕ := [756, 764, 836, 852, 876, 892, 956, 988, 1004, 1012, 1076, 1100]

private theorem certified2 (n : ℕ) (hn : n ∈ group2) : HasMH 128 n := by
  simp only [group2, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact with_border (n := 188) 9 21
      [(1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (10, 23), (11, 23), (20, 23), (47, 1), (94, 1), (141, 1)]
      ![2134, 3342, 2844, 3536] ![0, 1, 1, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 191) 128 5 153
      [(1, 19), (2, 19), (3, 19), (4, 19), (7, 19), (8, 19), (11, 19), (21, 19), (22, 19), (29, 19)]
      44 49 96 31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 209) 128 4 157
      [(1, 45), (2, 45), (3, 45), (6, 45), (11, 9), (19, 5), (22, 9), (38, 5)]
      33 39 127 31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 213) 128 4 160
      [(1, 35), (2, 35), (3, 35), (7, 35), (11, 35), (21, 35), (71, 1), (142, 1)]
      9 1 9 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 219) 128 19 196
      [(1, 36), (2, 36), (3, 36), (5, 36), (7, 36), (15, 36), (73, 1), (146, 1)]
      120 109 118 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 223) 128 2 112
      [(1, 37), (3, 37), (5, 37), (9, 37), (13, 37), (19, 37)]
      55 31 62 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact with_border (n := 238) 27 97
      [(1, 16), (2, 16), (3, 16), (4, 16), (5, 16), (6, 16), (7, 16), (11, 16), (13, 16), (14, 16), (17, 2), (19, 16), (22, 16), (26, 16), (34, 2), (38, 16), (51, 2), (68, 2), (85, 2), (102, 2), (119, 1)]
      ![2272963, 2536672, 1680593, 3008214] ![1, 0, 0, 0] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 247) 128 4 62
      [(1, 18), (2, 18), (3, 18), (5, 18), (6, 18), (10, 18), (11, 18), (13, 9), (15, 18), (17, 18), (19, 6), (22, 18), (23, 18), (26, 9), (33, 18), (38, 6)]
      41088 16037 63363 6693 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 251) 128 4 63
      [(1, 25), (2, 25), (3, 25), (6, 25), (7, 25), (9, 25), (14, 25), (17, 25), (18, 25), (34, 25)]
      119 41 112 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 253) 128 3 169
      [(1, 55), (2, 55), (5, 55), (7, 55), (11, 11), (23, 5), (46, 5), (55, 11)]
      43 28 99 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 269) 128 5 54
      [(1, 67), (2, 67), (4, 67), (7, 67)]
      7 6 14 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact with_border (n := 274) 15 201
      [(1, 34), (2, 34), (3, 34), (4, 34), (5, 34), (6, 34), (7, 34), (10, 34), (137, 1)]
      ![450, 628, 964, 662] ![0, 1, 1, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def group3 : List ℕ := [1108, 1148, 1212, 1220, 1244, 1276, 1340, 1364, 1388, 1396, 1492, 1508]

private theorem certified3 (n : ℕ) (hn : n ∈ group3) : HasMH 128 n := by
  simp only [group3, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasMH_of_orbits (n := 277) 128 16 52
      [(1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 23), (7, 23), (8, 23), (9, 23), (11, 23), (12, 23), (24, 23)]
      21 12 42 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 287) 128 2 144
      [(1, 60), (3, 60), (5, 60), (7, 20), (11, 60), (21, 20), (41, 3), (123, 3)]
      82 41 195 56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 303) 128 4 76
      [(1, 50), (2, 50), (3, 50), (5, 50), (6, 50), (7, 50), (101, 1), (202, 1)]
      100 98 115 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 305) 128 6 51
      [(1, 60), (2, 60), (3, 60), (4, 60), (5, 60), (61, 1), (122, 1), (183, 1), (244, 1)]
      126 62 170 60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 311) 128 7 89
      [(1, 31), (2, 31), (3, 31), (5, 31), (9, 31), (11, 31), (17, 31), (19, 31), (23, 31), (33, 31)]
      184 39 148 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 319) 128 4 80
      [(1, 70), (2, 70), (3, 70), (6, 70), (11, 14), (22, 14), (29, 5), (58, 5)]
      74 104 64 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 335) 128 4 84
      [(1, 66), (2, 66), (5, 33), (10, 33), (11, 66), (17, 66), (67, 2), (134, 2)]
      81 113 195 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 341) 128 9 38
      [(1, 15), (2, 15), (3, 15), (4, 15), (5, 15), (6, 15), (7, 15), (8, 15), (11, 15), (12, 15), (13, 15), (14, 15), (15, 15), (16, 15), (19, 15), (24, 15), (26, 15), (29, 15), (31, 5), (32, 15), (33, 15), (48, 15), (52, 15), (62, 5)]
      10521 4359456 5172475 10265 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact with_border (n := 346) 23 331
      [(1, 43), (2, 43), (3, 43), (4, 43), (6, 43), (8, 43), (9, 43), (17, 43), (173, 1)]
      ![394, 666, 690, 620] ![0, 1, 1, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 349) 128 9 194
      [(1, 87), (2, 87), (3, 87), (6, 87)]
      5 7 14 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 373) 128 12 342
      [(1, 31), (2, 31), (3, 31), (4, 31), (6, 31), (7, 31), (8, 31), (9, 31), (11, 31), (14, 31), (16, 31), (18, 31)]
      412 389 503 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 377) 128 3 126
      [(1, 84), (2, 84), (4, 84), (7, 84), (13, 28), (29, 3), (58, 3), (116, 3), (203, 3)]
      105 106 193 51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def group4 : List ℕ := [1588, 1612, 1652, 1780, 1844, 1852, 1892, 2164, 2172, 2276, 2284, 2356]

private theorem certified4 (n : ℕ) (hn : n ∈ group4) : HasMH 128 n := by
  simp only [group4, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasMH_of_orbits (n := 397) 128 106 206
      [(1, 33), (2, 33), (3, 33), (4, 33), (5, 33), (6, 33), (8, 33), (9, 33), (11, 33), (18, 33), (22, 33), (33, 33)]
      249 193 234 32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 403) 128 11 110
      [(1, 60), (2, 60), (3, 60), (4, 60), (7, 60), (9, 60), (13, 30), (31, 12)]
      192 96 195 51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 413) 128 4 310
      [(1, 87), (2, 87), (3, 87), (6, 87), (7, 29), (14, 29), (59, 3), (177, 3)]
      100 51 124 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 445) 128 9 99
      [(1, 44), (2, 44), (3, 44), (4, 44), (5, 44), (6, 44), (7, 44), (8, 44), (14, 44), (15, 44), (89, 2), (178, 2)]
      3266 3124 2588 1407 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 461) 128 5 369
      [(1, 115), (2, 115), (3, 115), (4, 115)]
      1 0 2 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 463) 128 8 58
      [(1, 77), (2, 77), (3, 77), (4, 77), (5, 77), (7, 77)]
      7 3 14 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 473) 128 9 368
      [(1, 105), (2, 105), (3, 105), (6, 105), (11, 21), (22, 21), (43, 5), (86, 5)]
      100 0 100 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 541) 128 27 521
      [(1, 45), (2, 45), (3, 45), (4, 45), (5, 45), (6, 45), (7, 45), (8, 45), (10, 45), (11, 45), (12, 45), (24, 45)]
      262 273 805 406 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 543) 128 4 136
      [(1, 90), (2, 90), (3, 90), (5, 90), (6, 90), (7, 90), (181, 1), (362, 1)]
      80 97 72 30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 569) 128 5 114
      [(1, 71), (2, 71), (3, 71), (4, 71), (6, 71), (8, 71), (12, 71), (24, 71)]
      4 2 16 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 571) 128 4 143
      [(1, 57), (2, 57), (3, 57), (5, 57), (6, 57), (10, 57), (11, 57), (15, 57), (25, 57), (33, 57)]
      400 386 507 103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 589) 128 9 131
      [(1, 45), (2, 45), (3, 45), (4, 45), (6, 45), (8, 45), (12, 45), (16, 45), (17, 45), (19, 15), (23, 45), (31, 9), (32, 45), (34, 45), (57, 15), (62, 9)]
      2697 13823 24507 4267 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def group5 : List ℕ := [2420, 2484, 2492, 2516, 2612, 2620, 2652, 2668, 2756, 2780, 2788, 2796]

private theorem certified5 (n : ℕ) (hn : n ∈ group5) : HasMH 128 n := by
  simp only [group5, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasMH_of_orbits (n := 605) 128 2 303
      [(1, 220), (3, 220), (5, 110), (11, 20), (33, 20), (55, 10), (121, 4)]
      54 24 88 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 621) 128 2 311
      [(1, 198), (3, 66), (5, 198), (9, 22), (15, 66), (23, 18), (27, 11), (45, 22), (69, 6), (135, 11), (207, 2)]
      867 490 1710 120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 623) 128 23 298
      [(1, 264), (3, 264), (7, 88), (89, 3), (267, 3)]
      13 12 26 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 629) 128 25 151
      [(1, 72), (2, 72), (3, 72), (4, 72), (5, 72), (6, 72), (8, 72), (11, 72), (17, 18), (34, 18), (37, 8), (111, 8)]
      1460 768 2635 768 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact with_border (n := 652) 9 145
      [(1, 81), (2, 81), (3, 81), (4, 81), (5, 81), (6, 81), (8, 81), (15, 81), (163, 1), (326, 1), (489, 1)]
      ![2490, 366, 3462, 3380] ![1, 0, 0, 0] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 655) 128 4 164
      [(1, 130), (2, 130), (3, 130), (5, 65), (6, 130), (10, 65), (131, 2), (262, 2)]
      100 100 121 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact with_border (n := 662) 33 321
      [(1, 55), (2, 55), (3, 55), (4, 55), (5, 55), (7, 55), (8, 55), (11, 55), (14, 55), (17, 55), (22, 55), (28, 55), (331, 1)]
      ![4962, 9940, 9530, 9532] ![0, 1, 1, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 667) 128 4 167
      [(1, 154), (2, 154), (5, 154), (10, 154), (23, 14), (29, 11), (46, 14), (145, 11)]
      101 48 246 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 689) 128 3 230
      [(1, 156), (2, 156), (4, 156), (7, 156), (13, 52), (53, 3), (106, 3), (212, 3), (371, 3)]
      36 16 85 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 695) 128 4 174
      [(1, 138), (2, 138), (5, 69), (7, 138), (10, 69), (14, 138), (139, 2), (278, 2)]
      14 14 20 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 697) 128 5 279
      [(1, 80), (2, 80), (3, 80), (4, 80), (6, 80), (7, 80), (8, 80), (14, 80), (17, 20), (41, 16), (51, 20)]
      673 80 1286 124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 699) 128 7 100
      [(1, 116), (2, 116), (3, 116), (5, 116), (9, 116), (10, 116), (233, 1), (466, 1)]
      123 111 117 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def group6 : List ℕ := [2884, 2892, 2924, 2932, 2996, 3028, 3044, 3052, 3124, 3140, 3148, 3156]

private theorem certified6 (n : ℕ) (hn : n ∈ group6) : HasMH 128 n := by
  simp only [group6, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasMH_of_orbits (n := 721) 128 2 361
      [(1, 51), (3, 51), (7, 51), (9, 51), (11, 51), (13, 51), (21, 51), (27, 51), (29, 51), (33, 51), (37, 51), (39, 51), (59, 51), (87, 51), (103, 3), (309, 3)]
      11414 8326 11414 3357 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 723) 128 17 638
      [(1, 80), (2, 80), (3, 80), (4, 80), (5, 80), (6, 80), (9, 80), (10, 80), (13, 80), (241, 2)]
      801 785 857 461 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 731) 128 9 325
      [(1, 168), (2, 168), (3, 168), (6, 168), (17, 21), (34, 21), (43, 8), (129, 8)]
      17 5 192 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 733) 128 10 220
      [(1, 61), (2, 61), (3, 61), (4, 61), (5, 61), (6, 61), (9, 61), (12, 61), (13, 61), (15, 61), (26, 61), (45, 61)]
      34 42 74 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 749) 128 4 562
      [(1, 159), (2, 159), (3, 159), (5, 159), (7, 53), (14, 53), (107, 3), (321, 3)]
      126 53 127 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 757) 128 70 292
      [(1, 63), (2, 63), (4, 63), (5, 63), (7, 63), (8, 63), (10, 63), (14, 63), (20, 63), (28, 63), (31, 63), (40, 63)]
      625 649 2047 32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 761) 128 16 333
      [(1, 95), (2, 95), (3, 95), (4, 95), (6, 95), (8, 95), (12, 95), (24, 95)]
      87 55 255 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 763) 128 60 674
      [(1, 54), (2, 54), (3, 54), (4, 54), (5, 54), (6, 54), (7, 54), (8, 54), (10, 54), (14, 54), (15, 54), (20, 54), (30, 54), (40, 54), (109, 3), (327, 3)]
      16960 512 65023 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 781) 128 3 521
      [(1, 35), (2, 35), (4, 35), (7, 35), (8, 35), (11, 35), (14, 35), (16, 35), (17, 35), (19, 35), (23, 35), (28, 35), (31, 35), (38, 35), (41, 35), (43, 35), (47, 35), (62, 35), (67, 35), (71, 5), (77, 35), (79, 35), (86, 35), (142, 5)]
      2613082 482664 2804538 4202661 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 785) 128 44 339
      [(1, 78), (2, 78), (3, 78), (5, 78), (6, 78), (7, 78), (9, 78), (10, 78), (21, 78), (27, 78), (157, 2), (314, 2)]
      3242 3273 2448 1548 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 787) 128 9 175
      [(1, 131), (2, 131), (3, 131), (4, 131), (6, 131), (12, 131)]
      30 15 30 26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 789) 128 4 592
      [(1, 131), (2, 131), (3, 131), (5, 131), (7, 131), (15, 131), (263, 1), (526, 1)]
      124 13 124 109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def group7 : List ℕ := [3180, 3268, 3284, 3292, 3404, 3412, 3428, 3516, 3532, 3636, 3652, 3668]

private theorem certified7 (n : ℕ) (hn : n ∈ group7) : HasMH 128 n := by
  simp only [group7, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact with_border (n := 794) 27 647
      [(1, 66), (2, 66), (3, 66), (4, 66), (5, 66), (6, 66), (7, 66), (9, 66), (10, 66), (12, 66), (15, 66), (18, 66), (397, 1)]
      ![4430, 10012, 10066, 15044] ![0, 1, 1, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 817) 128 9 454
      [(1, 63), (2, 63), (3, 63), (4, 63), (5, 63), (6, 63), (7, 63), (10, 63), (12, 63), (13, 63), (14, 63), (19, 21), (20, 63), (38, 21), (43, 9), (86, 9)]
      10240 4217 14678 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 821) 128 16 154
      [(1, 205), (2, 205), (4, 205), (8, 205)]
      6 2 5 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 823) 128 8 103
      [(1, 137), (2, 137), (3, 137), (4, 137), (5, 137), (6, 137)]
      2 1 8 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 851) 128 3 284
      [(1, 198), (2, 198), (5, 198), (7, 198), (23, 18), (37, 11), (46, 18), (185, 11)]
      127 102 245 57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 853) 128 9 474
      [(1, 71), (2, 71), (3, 71), (4, 71), (5, 71), (6, 71), (10, 71), (11, 71), (12, 71), (13, 71), (17, 71), (19, 71)]
      85 83 94 121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 857) 128 16 375
      [(1, 107), (2, 107), (3, 107), (4, 107), (5, 107), (6, 107), (8, 107), (10, 107)]
      7 6 29 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 879) 128 4 220
      [(1, 146), (2, 146), (3, 146), (6, 146), (7, 146), (14, 146), (293, 1), (586, 1)]
      84 97 91 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 883) 128 22 281
      [(1, 147), (2, 147), (4, 147), (7, 147), (11, 147), (13, 147)]
      63 55 59 31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact with_border (n := 908) 9 101
      [(1, 113), (2, 113), (3, 113), (4, 113), (5, 113), (8, 113), (10, 113), (15, 113), (227, 1), (454, 1), (681, 1)]
      ![2478, 378, 3504, 3416] ![1, 0, 0, 0] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 913) 128 3 609
      [(1, 205), (2, 205), (5, 205), (7, 205), (11, 41), (22, 41), (83, 5), (166, 5)]
      93 121 72 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 917) 128 4 688
      [(1, 195), (2, 195), (3, 195), (6, 195), (7, 65), (14, 65), (131, 3), (393, 3)]
      118 109 73 28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def group8 : List ℕ := [3708, 3764, 3772, 3812, 3820, 3836, 3892, 3916, 3940, 3956, 3964, 4044]

private theorem certified8 (n : ℕ) (hn : n ∈ group8) : HasMH 128 n := by
  simp only [group8, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasMH_of_orbits (n := 927) 128 2 464
      [(1, 102), (3, 102), (5, 102), (7, 102), (9, 51), (11, 102), (15, 102), (17, 102), (27, 51), (53, 102), (103, 6), (309, 2)]
      1909 1637 3257 82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 941) 128 5 753
      [(1, 235), (2, 235), (3, 235), (4, 235)]
      6 1 13 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 943) 128 2 472
      [(1, 220), (3, 220), (5, 220), (7, 220), (23, 20), (41, 11), (69, 20), (205, 11)]
      115 39 167 42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 953) 128 15 826
      [(1, 119), (2, 119), (3, 119), (4, 119), (5, 119), (8, 119), (10, 119), (20, 119)]
      36 59 126 63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 955) 128 4 239
      [(1, 190), (2, 190), (5, 95), (7, 190), (11, 190), (35, 95), (191, 2), (382, 2)]
      212 106 213 111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 959) 128 2 480
      [(1, 204), (3, 204), (7, 68), (17, 204), (21, 68), (23, 204), (137, 3), (411, 3)]
      94 121 222 103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 973) 128 4 730
      [(1, 69), (2, 69), (3, 69), (5, 69), (6, 69), (7, 69), (10, 69), (11, 69), (14, 69), (15, 69), (22, 69), (29, 69), (33, 69), (41, 69), (139, 3), (417, 3)]
      3747 4196 20099 9786 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 979) 128 5 196
      [(1, 220), (2, 220), (3, 220), (6, 220), (11, 44), (33, 44), (89, 5), (178, 5)]
      76 112 198 63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 985) 128 4 739
      [(1, 98), (2, 98), (3, 98), (5, 98), (6, 98), (7, 98), (10, 98), (11, 98), (21, 98), (33, 98), (197, 2), (394, 2)]
      3520 3624 2126 1113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 989) 128 9 110
      [(1, 231), (2, 231), (5, 231), (10, 231), (23, 21), (43, 11), (46, 21), (215, 11)]
      127 99 114 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 991) 128 8 124
      [(1, 165), (2, 165), (3, 165), (4, 165), (6, 165), (7, 165)]
      8 5 27 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1011) 128 28 325
      [(1, 168), (2, 168), (3, 168), (5, 168), (10, 168), (15, 168), (337, 1), (674, 1)]
      108 102 110 63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def group9 : List ℕ := [4084, 4148, 4172, 4188, 4196, 4204, 4292, 4316, 4332, 4404, 4468, 4532]

private theorem certified9 (n : ℕ) (hn : n ∈ group9) : HasMH 128 n := by
  simp only [group9, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasMH_of_orbits (n := 1021) 128 12 936
      [(1, 85), (2, 85), (3, 85), (5, 85), (6, 85), (10, 85), (15, 85), (17, 85), (23, 85), (30, 85), (31, 85), (46, 85)]
      1757 506 1779 96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1037) 128 12 605
      [(1, 240), (2, 240), (3, 240), (6, 240), (17, 15), (34, 15), (51, 15), (61, 16), (102, 15)]
      371 216 374 194 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1043) 128 2 522
      [(1, 444), (3, 444), (7, 148), (149, 3), (447, 3)]
      10 11 25 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1047) 128 4 262
      [(1, 174), (2, 174), (3, 174), (5, 174), (6, 174), (7, 174), (349, 1), (698, 1)]
      86 127 92 30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1049) 128 4 787
      [(1, 131), (2, 131), (3, 131), (5, 131), (6, 131), (7, 131), (10, 131), (14, 131)]
      56 29 39 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1051) 128 9 584
      [(1, 105), (2, 105), (3, 105), (4, 105), (5, 105), (6, 105), (7, 105), (10, 105), (12, 105), (14, 105)]
      392 231 407 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1073) 128 4 805
      [(1, 126), (2, 126), (3, 126), (5, 126), (9, 126), (15, 126), (23, 126), (27, 126), (29, 18), (37, 14), (58, 18), (74, 14)]
      2709 3417 2666 601 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1079) 128 2 540
      [(1, 492), (7, 492), (13, 82), (83, 12)]
      12 1 12 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1083) 128 5 650
      [(1, 342), (2, 342), (3, 171), (6, 171), (19, 18), (38, 18), (57, 9), (114, 9), (361, 2)]
      426 196 511 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1101) 128 4 826
      [(1, 183), (2, 183), (3, 183), (5, 183), (9, 183), (10, 183), (367, 1), (734, 1)]
      98 96 109 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1117) 128 3 745
      [(1, 93), (2, 93), (4, 93), (5, 93), (7, 93), (8, 93), (14, 93), (16, 93), (25, 93), (32, 93), (35, 93), (49, 93)]
      511 158 294 78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1133) 128 4 850
      [(1, 255), (2, 255), (3, 255), (6, 255), (11, 51), (33, 51), (103, 5), (206, 5)]
      55 5 100 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def group10 : List ℕ := [4556, 4580, 4660, 4700, 4708, 4796, 4812, 4820, 4844, 4852, 4916, 4924]

private theorem certified10 (n : ℕ) (hn : n ∈ group10) : HasMH 128 n := by
  simp only [group10, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasMH_of_orbits (n := 1139) 128 19 60
      [(1, 264), (2, 264), (3, 264), (6, 264), (17, 33), (34, 33), (67, 8), (201, 8)]
      240 207 169 105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1145) 128 3 382
      [(1, 228), (2, 228), (4, 228), (5, 57), (7, 228), (10, 57), (20, 57), (35, 57), (229, 4)]
      511 447 479 232 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1165) 128 6 971
      [(1, 232), (2, 232), (3, 232), (4, 232), (5, 232), (233, 1), (466, 1), (699, 1), (932, 1)]
      123 58 161 60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1175) 128 2 588
      [(1, 460), (5, 92), (11, 460), (25, 23), (47, 20), (55, 92), (125, 23), (235, 4)]
      221 194 221 202 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1177) 128 3 785
      [(1, 265), (2, 265), (5, 265), (10, 265), (11, 53), (22, 53), (107, 5), (214, 5)]
      111 108 110 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1199) 128 20 60
      [(1, 270), (2, 270), (7, 270), (11, 54), (14, 270), (22, 54), (109, 5), (218, 5)]
      121 104 82 63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1203) 128 7 172
      [(1, 200), (2, 200), (3, 200), (9, 200), (13, 200), (17, 200), (401, 1), (802, 1)]
      93 85 89 63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1205) 128 3 402
      [(1, 120), (2, 120), (5, 120), (7, 120), (11, 120), (14, 120), (17, 120), (29, 120), (35, 120), (58, 120), (241, 4)]
      358 326 1660 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1211) 128 4 303
      [(1, 258), (2, 258), (3, 258), (6, 258), (7, 86), (14, 86), (173, 3), (519, 3)]
      112 32 223 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1213) 128 13 280
      [(1, 101), (2, 101), (3, 101), (4, 101), (5, 101), (8, 101), (9, 101), (10, 101), (15, 101), (19, 101), (20, 101), (38, 101)]
      40 20 69 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1229) 128 6 205
      [(1, 307), (2, 307), (3, 307), (4, 307)]
      1 0 2 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1231) 128 29 849
      [(1, 123), (2, 123), (3, 123), (4, 123), (5, 123), (6, 123), (8, 123), (12, 123), (15, 123), (23, 123)]
      84 117 67 97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def group11 : List ℕ := [4972, 5068, 5076, 5092, 5204, 5332, 5372, 5436, 5452, 5476, 5572, 5588]

private theorem certified11 (n : ℕ) (hn : n ∈ group11) : HasMH 128 n := by
  simp only [group11, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasMH_of_orbits (n := 1243) 128 9 1105
      [(1, 280), (2, 280), (3, 280), (6, 280), (11, 56), (33, 56), (113, 5), (226, 5)]
      60 19 106 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1267) 128 2 634
      [(1, 180), (3, 180), (5, 180), (7, 180), (15, 180), (23, 180), (31, 180), (181, 3), (543, 3)]
      177 247 433 185 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1269) 128 2 635
      [(1, 414), (3, 138), (5, 414), (9, 46), (15, 138), (27, 23), (45, 46), (47, 18), (135, 23), (141, 6), (423, 2)]
      1641 923 1717 352 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1273) 128 4 955
      [(1, 99), (2, 99), (3, 99), (5, 99), (6, 99), (9, 99), (10, 99), (15, 99), (18, 99), (19, 33), (29, 99), (30, 99), (38, 33), (45, 99), (67, 9), (134, 9)]
      14905 1777 30728 49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1301) 128 6 217
      [(1, 325), (2, 325), (3, 325), (4, 325)]
      5 7 5 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1333) 128 9 1185
      [(1, 105), (2, 105), (3, 105), (5, 105), (6, 105), (7, 105), (10, 105), (11, 105), (14, 105), (15, 105), (22, 105), (29, 105), (31, 21), (43, 15), (62, 21), (129, 15)]
      20480 8848 61440 16341 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1343) 128 2 672
      [(1, 312), (3, 312), (5, 312), (15, 312), (17, 39), (51, 39), (79, 8), (237, 8)]
      240 240 247 216 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1359) 128 5 272
      [(1, 150), (2, 150), (3, 150), (4, 150), (7, 150), (9, 75), (13, 150), (21, 150), (23, 150), (27, 75), (151, 6), (453, 2)]
      1858 1734 1915 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1363) 128 20 886
      [(1, 322), (2, 322), (4, 322), (8, 322), (29, 46), (47, 7), (94, 7), (188, 7), (376, 7)]
      254 202 233 115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1369) 128 7 978
      [(1, 333), (2, 333), (3, 333), (5, 333), (37, 9), (74, 9), (111, 9), (185, 9)]
      241 82 232 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1393) 128 2 697
      [(1, 99), (3, 99), (5, 99), (7, 99), (9, 99), (11, 99), (13, 99), (17, 99), (19, 99), (21, 99), (31, 99), (39, 99), (57, 99), (93, 99), (199, 3), (597, 3)]
      31289 11364 31289 10792 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1397) 128 9 621
      [(1, 315), (2, 315), (3, 315), (6, 315), (11, 63), (33, 63), (127, 5), (254, 5)]
      101 5 116 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def group12 : List ℕ := [5612, 5732, 5812, 5860, 5876, 6116, 6196, 6228, 6260, 6348, 6356, 6388]

private theorem certified12 (n : ℕ) (hn : n ∈ group12) : HasMH 128 n := by
  simp only [group12, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasMH_of_orbits (n := 1403) 128 15 1216
      [(1, 330), (2, 330), (3, 330), (6, 330), (23, 15), (46, 15), (61, 22), (69, 15), (138, 15)]
      68 112 224 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1433) 128 2 717
      [(1, 179), (3, 179), (5, 179), (9, 179), (13, 179), (19, 179), (25, 179), (27, 179)]
      127 120 72 110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1453) 128 3 969
      [(1, 363), (2, 363), (4, 363), (8, 363)]
      7 2 5 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1465) 128 17 948
      [(1, 292), (2, 292), (4, 292), (5, 73), (8, 292), (10, 73), (20, 73), (40, 73), (293, 4)]
      447 407 511 96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1469) 128 3 490
      [(1, 336), (2, 336), (4, 336), (7, 336), (13, 112), (113, 3), (226, 3), (452, 3), (791, 3)]
      125 110 195 48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1529) 128 4 1147
      [(1, 345), (2, 345), (3, 345), (6, 345), (11, 69), (22, 69), (139, 5), (278, 5)]
      108 100 106 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1549) 128 12 1420
      [(1, 387), (2, 387), (3, 387), (6, 387)]
      3 3 6 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact with_border (n := 1556) 9 173
      [(1, 194), (2, 194), (3, 194), (4, 194), (6, 194), (7, 194), (8, 194), (21, 194), (389, 1), (778, 1), (1167, 1)]
      ![2108, 372, 3012, 286] ![0, 1, 1, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1565) 128 24 1239
      [(1, 156), (2, 156), (4, 156), (5, 156), (7, 156), (8, 156), (14, 156), (17, 156), (25, 156), (34, 156), (313, 2), (626, 2)]
      3831 3831 2885 1210 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1587) 128 2 794
      [(1, 506), (3, 253), (5, 506), (15, 253), (23, 22), (69, 11), (115, 22), (345, 11), (529, 2)]
      421 391 466 90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1589) 128 2 795
      [(1, 678), (3, 678), (7, 226), (227, 3), (681, 3)]
      9 13 29 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1597) 128 10 1118
      [(1, 133), (2, 133), (4, 133), (5, 133), (7, 133), (11, 133), (13, 133), (17, 133), (19, 133), (29, 133), (43, 133), (86, 133)]
      102 44 436 63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def group13 : List ℕ := [6484, 6588, 6644, 6716, 6740, 6772, 6980, 7012, 7124, 7260, 7268, 7372]

private theorem certified13 (n : ℕ) (hn : n ∈ group13) : HasMH 128 n := by
  simp only [group13, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasMH_of_orbits (n := 1621) 128 34 1478
      [(1, 135), (2, 135), (4, 135), (5, 135), (7, 135), (8, 135), (10, 135), (14, 135), (17, 135), (20, 135), (28, 135), (40, 135)]
      403 204 458 39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact with_border (n := 1646) 25 1251
      [(1, 137), (2, 137), (3, 137), (4, 137), (5, 137), (6, 137), (8, 137), (9, 137), (10, 137), (12, 137), (15, 137), (17, 137), (823, 1)]
      ![5348, 10026, 11480, 8662] ![0, 1, 1, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1661) 128 5 1329
      [(1, 75), (2, 75), (3, 75), (4, 75), (6, 75), (7, 75), (8, 75), (11, 75), (12, 75), (13, 75), (14, 75), (16, 75), (21, 75), (23, 75), (28, 75), (32, 75), (33, 75), (41, 75), (47, 75), (82, 75), (94, 75), (151, 5), (169, 75), (302, 5)]
      7303101 6225791 10485760 4992269 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1679) 128 6 280
      [(1, 396), (5, 396), (13, 396), (19, 396), (23, 36), (73, 11), (115, 36), (365, 11)]
      47 15 240 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1685) 128 3 562
      [(1, 168), (2, 168), (4, 168), (5, 168), (8, 168), (11, 168), (19, 168), (22, 168), (25, 168), (44, 168), (337, 4)]
      509 109 1656 40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1693) 128 9 1505
      [(1, 423), (2, 423), (3, 423), (5, 423)]
      15 1 15 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1745) 128 4 1309
      [(1, 174), (2, 174), (3, 174), (5, 174), (6, 174), (7, 174), (9, 174), (10, 174), (11, 174), (17, 174), (349, 2), (698, 2)]
      3242 3273 2692 1304 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1753) 128 18 487
      [(1, 219), (2, 219), (3, 219), (5, 219), (6, 219), (7, 219), (10, 219), (14, 219)]
      40 54 47 29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1781) 128 3 594
      [(1, 408), (2, 408), (4, 408), (7, 408), (13, 136), (137, 3), (274, 3), (548, 3), (959, 3)]
      120 120 216 32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact with_border (n := 1814) 15 121
      [(1, 151), (2, 151), (3, 151), (4, 151), (5, 151), (8, 151), (9, 151), (10, 151), (11, 151), (16, 151), (25, 151), (32, 151), (907, 1)]
      ![5012, 8542, 9842, 11596] ![0, 1, 1, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1817) 128 2 909
      [(1, 429), (3, 429), (5, 429), (7, 429), (23, 39), (69, 39), (79, 11), (395, 11)]
      20 5 54 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hasMH_of_orbits (n := 1843) 128 25 1327
      [(1, 144), (2, 144), (5, 144), (7, 144), (10, 144), (11, 144), (13, 144), (14, 144), (19, 48), (22, 144), (26, 144), (31, 144), (35, 144), (95, 48), (97, 9), (194, 9)]
      57343 54317 64243 4129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def orders : List ℕ := group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13

theorem certified (n : ℕ) (hn : n ∈ orders) : HasMH 128 n := by
  simp only [orders,List.mem_append,or_assoc] at hn
  rcases hn with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact certified1 n h
  · exact certified2 n h
  · exact certified3 n h
  · exact certified4 n h
  · exact certified5 n h
  · exact certified6 n h
  · exact certified7 n h
  · exact certified8 n h
  · exact certified9 n h
  · exact certified10 n h
  · exact certified11 n h
  · exact certified12 n h
  · exact certified13 n h

#print axioms certified

end HadamardMod128Census
