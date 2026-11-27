import Unsolved.Papers.HadamardProductMaskOrbit

/-!
# A modular Hadamard matrix of order 6876

The four words live on the noncyclic group C₃ × C₃ × C₁₉₁. Their slices
depend on the zero status of the first two coordinates. Their four binary
class masks are 3, 181, 1095 and 1067 in the order of the four input words. The theorem checks representatives for the square subgroup on the last
coordinate and proves that their orbits exhaust the displacements.
-/

namespace HadamardMod128ProductSeed

open HadamardModular HadamardGoethalsSeidel HadamardProductMasks

private abbrev Outer := Fin 3 × Fin 3

private def slice (zz zn nz nn : ℕ) (x : Outer) : ℕ :=
  if x.1=0 then (if x.2=0 then zz else zn) else (if x.2=0 then nz else nn)

private def word0 : Outer → ℕ := slice 0x7ffffffffffffffffffffffffffffffffffffffffffffffe 0x0 0x0 0x0
private def word1 : Outer → ℕ := slice 0x112160d566905e7236839d71463e93b185f69954f97b77e 0x7eede9f2a996fa18dc97c628eb9c16c4e7a0966ab0684881 0x7eede9f2a996fa18dc97c628eb9c16c4e7a0966ab0684881 0x0
private def word2 : Outer → ℕ := slice 0x7ffffffffffffffffffffffffffffffffffffffffffffffe 0x1 0x112160d566905e7236839d71463e93b185f69954f97b77e 0x7eede9f2a996fa18dc97c628eb9c16c4e7a0966ab0684880
private def word3 : Outer → ℕ := slice 0x7ffffffffffffffffffffffffffffffffffffffffffffffe 0x112160d566905e7236839d71463e93b185f69954f97b77e 0x1 0x7eede9f2a996fa18dc97c628eb9c16c4e7a0966ab0684880

private def gram (b : Outer) (z : Fin 191) : ℤ :=
  shiftedDot word0 (b,z) + shiftedDot word1 (b,z) +
  shiftedDot word2 (b,z) + shiftedDot word3 (b,z)

private def starts : List (Fin 191 × ℕ) := [(1,95), (19,95)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem words_fixed : ∀ x (i : Fin 191),
    (word0 x).testBit (170*i).val = (word0 x).testBit i.val ∧
    (word1 x).testBit (170*i).val = (word1 x).testBit i.val ∧
    (word2 x).testBit (170*i).val = (word2 x).testBit i.val ∧
    (word3 x).testBit (170*i).val = (word3 x).testBit i.val := by decide +kernel

private theorem gram_mul (b : Outer) (z : Fin 191) : gram b (170*z) = gram b z := by
  have inv : (170*100 : Fin 191)=1 := by decide
  simp only [gram,shiftedDot_mul word0 170 100 inv (fun x i => (words_fixed x i).1),
    shiftedDot_mul word1 170 100 inv (fun x i => (words_fixed x i).2.1),
    shiftedDot_mul word2 170 100 inv (fun x i => (words_fixed x i).2.2.1),
    shiftedDot_mul word3 170 100 inv (fun x i => (words_fixed x i).2.2.2)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem witnesses (s : Outer × Fin 191) (hs : s≠0) : gram s.1 s.2 % 128 = 0 := by
  rcases s with ⟨b,z⟩
  change gram b z % 128 = 0
  by_cases hz : z=0
  · subst z
    have base : ∀ b : Outer, b ≠ 0 → gram b 0 % 128 = 0 := by decide +kernel
    exact base b (fun e => hs (by simp [e]))
  apply HadamardMaskOrbit.covered_sound 170 (fun z => gram b z % 128 = 0)
    (fun x hx => by simpa only [gram_mul] using hx) starts z hz
  · have base : ∀ b : Outer, gram b 1 % 128 = 0 ∧ gram b 19 % 128 = 0 := by decide +kernel
    simp only [starts, List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl|rfl)
    · exact (base b).1
    · exact (base b).2
  · have cover : HadamardMaskOrbit.covered (170 : Fin 191) starts = 2^191-1 := by decide +kernel
    rw [cover, Nat.testBit_two_pow_sub_one, decide_eq_true z.isLt]

theorem order6876 : HasMH 128 6876 := by
  have h := HadamardGoethalsSeidel.construct (isSign (n:=191) (m:=128) word0)
    (isSign word1) (isSign word2) (isSign word3) (fun s hs => by
      simp only [corr_eq]
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 128).mpr
        (Int.dvd_of_emod_eq_zero (witnesses s hs))
      simpa only [gram, Int.cast_add, Prod.mk.eta] using hz)
  simpa using h

#print axioms order6876

end HadamardMod128ProductSeed
