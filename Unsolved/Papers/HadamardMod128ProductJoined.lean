import Unsolved.Papers.HadamardJoinedMasks
import Unsolved.Papers.HadamardProductMaskOrbit

/-!
# Joined modulus-128 matrices at orders 4348 and 6268

At 4348 the two additive groups have sizes 16·11 and 911. At 6268
they have sizes 9·151 and 208. Each mask contains the negative entries
on a cyclic slice. At 6268 the two arrays are
taken in reverse order and the length-208 side uses cyclic coordinates.
-/

namespace HadamardMod128ProductJoined
open HadamardModular HadamardGoethalsSeidel HadamardJoinedMasks HadamardProductMasks
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem product_compensates {O : Type*} [Fintype O] [AddCommGroup O]
    {n v : ℕ} [NeZero n] (p : Fin 4 → O → ℕ)
    (hc : ∀ s : O × Fin n, s ≠ 0 → ((∑ k, shiftedDot (p k) s) + 4 * v) % 128 = 0) :
    HadamardJoinedArrays.compensates (fun k => HadamardProductMasks.signs (m:=128) (n:=n) (p k)) v := by
  intro s hs
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 128).mpr
    (Int.dvd_of_emod_eq_zero (hc s hs))
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_sum] at hh
  simp only [HadamardProductMasks.corr_eq]
  simpa only [neg_mul] using eq_neg_of_add_eq_zero_left hh

/-- Check the product side of a join on representatives of the cyclic shifts. -/
theorem check_slices {O : Type*} [Fintype O] [AddCommGroup O]
    {n v : ℕ} [NeZero n] (p : Fin 4 → O → ℕ) (g h : Fin n) (l : List (Fin n × ℕ))
    (hu : g*h=1)
    (hw : ∀ k (b : O) (z : Fin n), (p k b).testBit (g*z).val = (p k b).testBit z.val)
    (all_shifts : HadamardMaskOrbit.covered g l = 2^n-1)
    (hz : ∀ b : O, b ≠ 0 → ((∑ k, shiftedDot (p k) (b, (0 : Fin n))) + 4*v) % 128 = 0)
    (ht : ∀ (b : O), ∀ c ∈ l, ((∑ k, shiftedDot (p k) (b,c.1)) + 4*v) % 128 = 0) :
    HadamardJoinedArrays.compensates (fun k => HadamardProductMasks.signs (m:=128) (n:=n) (p k)) v := by
  apply product_compensates
  rintro ⟨b,z⟩ hs
  by_cases he : z=0
  · subst z; exact hz b (fun hb => hs (by simp [hb]))
  apply HadamardMaskOrbit.covered_sound g
    (fun z => ((∑ k, shiftedDot (p k) (b,z)) + 4*v) % 128 = 0)
    (fun z hz => by simpa only [shiftedDot_mul _ g h hu (hw _) _ _] using hz) l z he (ht b)
  rw [all_shifts, Nat.testBit_two_pow_sub_one, decide_eq_true z.isLt]

private abbrev O4348 := Fin 2 × Fin 2 × Fin 2 × Fin 2

private def slices176 (k : Fin 4) (x : O4348) : ℕ :=
  ![![![![![0x5c5, 0x0], ![0x23b, 0x23b]], ![![0x23b, 0x23b], ![0x23b, 0x23b]]], ![![![0x0, 0x23b], ![0x0, 0x23b]], ![![0x0, 0x23b], ![0x23b, 0x0]]]],
    ![![![![0x5c4, 0x7fe], ![0x0, 0x0]], ![![0x0, 0x0], ![0x0, 0x0]]], ![![![0x7fe, 0x0], ![0x7fe, 0x0]], ![![0x7fe, 0x0], ![0x0, 0x7fe]]]],
    ![![![![0x23b, 0x23a], ![0x23a, 0x23a]], ![![0x23a, 0x23a], ![0x23a, 0x23a]]], ![![![0x23a, 0x23a], ![0x23a, 0x23a]], ![![0x23a, 0x23a], ![0x23a, 0x23a]]]],
    ![![![![0x7fe, 0x1], ![0x7ff, 0x7ff]], ![![0x7ff, 0x7ff], ![0x7ff, 0x7ff]]], ![![![0x1, 0x7ff], ![0x1, 0x7ff]], ![![0x1, 0x7ff], ![0x7ff, 0x1]]]]] k x.1 x.2.1 x.2.2.1 x.2.2.2

private def cyclic911 : Fin 4 → ℕ :=
  ![0x135e66ac7d6d9db13aa33df2d6e79b071fdddd4a5ff7ff5db77cec6f93df406f17eff7f3b7e721d933bfff2eebbf32e79b7f6bf5fdf57dffd75ea2fb75417ceb537ff8ffff7eab5f8b7bfd7b1d57f2974b5f9ffffffe0df9e9dfcffe1f1dfd7fc79f7ffe3d9fbe77ffb7fe776ff7efbfb77f,
    0x7fffffffeffffefffdfffffffffdfffffbe3ffbffffbffffffbfbfb6fffffffffadefd5ffbfadebffffbfbdffeffffffffffdffedbffdf7dfbffffbfefffffffffd9f7fdfff776ffffceffdce7fddfeffffffedfffdff7bffffdffffeffafebffbffeffff7ffffbce7dfbffff6bf7fe7fbde,
    0x4603c014bf11412349bef520631130c1b61c38ae8eb325d44380a16164a44e4128a3c16f05ac499bd80e89f5a0d62f664244b80108846794228619d6465bc25525990894fa40668aa4066cca57087c38ea29040ad8097ab63cd41b22808aa3c39204830719b9400065084d5602c2f823049,
    0x7fffbbfb9bdfffced7def3efaffbf5fde73eb7fdef5fa9bedcffffdfef23ffb6fd7f1ffcdf7fffe7edfe77fb9dd7cff9f7b5ffeffffba7ffadff5d5ffafedb3dffb67fbf16efffb1f6ff7efffbbefd7fbdf7fbfd3f3fffced7f6f76bf5efefd6ff7fdf77fafef9fbbeffffcedd6ffafbcdb7]

private theorem corr176 : HadamardJoinedArrays.compensates
    (fun k => HadamardProductMasks.signs (m:=128) (n:=11) (slices176 k)) 911 :=
  check_slices slices176 3 4 [(1,5),(2,5)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem corr911 : valid 911 176 cyclic911 :=
  valid_of_cover 911 176 cyclic911 2 456 [(1,91), (3,91), (5,91), (7,91), (9,91), (17,91), (21,91), (23,91), (35,91), (47,91)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order4348 : HasMH 128 4348 :=
  construct_with_right_cyclic (fun k => HadamardProductMasks.signs (m:=128) (n:=11) (slices176 k)) cyclic911
    ![44, 66, 14, 54] (by simp) (fun k => HadamardProductMasks.isSign (slices176 k))
    corr176 corr911
    (by simp_rw [HadamardProductMasks.sum_eq]; decide +kernel) (by decide +kernel)

#print axioms order4348

private abbrev O6268 := Fin 3 × Fin 3

private def slices1359 (k : Fin 4) (x : O6268) : ℕ :=
  ![![![0x7ffffffffffffffffffffffffffffffffffffe, 0x7fffffffffffffffffffffffffffffffffffff, 0x7fffffffffffffffffffffffffffffffffffff], ![0x7ffffffffffffffffffffffffffffffffffffe, 0x7ffffffffffffffffffffffffffffffffffffe, 0x7fffffffffffffffffffffffffffffffffffff], ![0x7ffffffffffffffffffffffffffffffffffffe, 0x7fffffffffffffffffffffffffffffffffffff, 0x7ffffffffffffffffffffffffffffffffffffe]],
    ![![0x130f01ba50429ecd7355314c86bdf5a27f0f37, 0x6cf0fe45afbd61328caaceb379420a5d80f0c8, 0x6cf0fe45afbd61328caaceb379420a5d80f0c8], ![0x130f01ba50429ecd7355314c86bdf5a27f0f36, 0x130f01ba50429ecd7355314c86bdf5a27f0f36, 0x6cf0fe45afbd61328caaceb379420a5d80f0c8], ![0x130f01ba50429ecd7355314c86bdf5a27f0f36, 0x6cf0fe45afbd61328caaceb379420a5d80f0c8, 0x130f01ba50429ecd7355314c86bdf5a27f0f36]],
    ![![0x130f01ba50429ecd7355314c86bdf5a27f0f36, 0x130f01ba50429ecd7355314c86bdf5a27f0f36, 0x130f01ba50429ecd7355314c86bdf5a27f0f36], ![0x6cf0fe45afbd61328caaceb379420a5d80f0c9, 0x6cf0fe45afbd61328caaceb379420a5d80f0c9, 0x130f01ba50429ecd7355314c86bdf5a27f0f36], ![0x6cf0fe45afbd61328caaceb379420a5d80f0c9, 0x130f01ba50429ecd7355314c86bdf5a27f0f36, 0x6cf0fe45afbd61328caaceb379420a5d80f0c9]],
    ![![0x130f01ba50429ecd7355314c86bdf5a27f0f37, 0x1, 0x1], ![0x1, 0x1, 0x1], ![0x1, 0x1, 0x1]]] k x.1 x.2

private def cyclic208 : Fin 4 → ℕ :=
  ![0x4c0b6052029914c1a6043028814d0a6153039815c0a705312980,
    0xa08c046923401a08d047823511a08d046822411a08d046823410,
    0x4c0b6052029914c0a6043028814d0a6153039814c0a705302980,
    0x8004002001000800400200100080040020010008004002000]

private theorem corr1359 : HadamardJoinedArrays.compensates
    (fun k => HadamardProductMasks.signs (m:=128) (n:=151) (slices1359 k)) 208 :=
  check_slices slices1359 5 121 [(1,75),(3,75)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem corr208 : valid 208 1359 cyclic208 :=
  valid_of_cover 208 1359 cyclic208 3 139 [(1,12), (2,6), (4,6), (5,12), (7,12), (8,3), (10,6), (11,12), (13,4), (14,6), (16,3), (17,12), (19,12), (20,6), (22,6), (23,12), (26,2), (28,6), (29,12), (32,3), (34,6), (38,6), (40,3), (46,6), (52,2), (56,3), (58,6), (64,3), (65,4), (68,6), (104,1), (112,3), (130,2), (136,3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order6268 : HasMH 128 6268 :=
  construct_with_right_cyclic (fun k => HadamardProductMasks.signs (m:=128) (n:=151) (slices1359 k)) cyclic208
    ![59, 7, 1, 39] (by simp) (fun k => HadamardProductMasks.isSign (slices1359 k))
    corr1359 corr208
    (by simp_rw [HadamardProductMasks.sum_eq]; decide +kernel) (by decide +kernel)

#print axioms order6268

end HadamardMod128ProductJoined
