import Unsolved.Papers.HadamardLineDirections
import Unsolved.Papers.HadamardModularExtension
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Prime-square seeds for modular Hadamard matrices

Every nonzero square residue modulo an odd prime is the residue of the square
of a larger odd prime. A choice of direction signs on the corresponding affine
plane gives a modular Hadamard matrix at that order.
-/

namespace HadamardSquareSeed

open scoped BigOperators

/-- Choose the negative directions to make the integer sum of the signs
equal to one minus the modulus. -/
private theorem direction_signs {ℓ t : ℕ} (ht : ℓ < t) (hℓ : Odd ℓ) (hot : Odd t)
    {ι : Type*} [Fintype ι] (hc : Fintype.card ι = t+1) :
    ∃ s : ι → ℤ, (∀ i, s i = 1 ∨ s i = -1) ∧ ∑ i, s i = 1-(ℓ:ℤ) := by
  classical
  let k := (t+ℓ)/2
  have hk : 2*k = t+ℓ := by
    obtain ⟨a, ha⟩ := hℓ
    obtain ⟨b, hb⟩ := hot
    dsimp [k]
    omega
  obtain ⟨D, _, hD⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset ι)) (n := k) (by rw [Finset.card_univ, hc]; omega)
  let s (i : ι) : ℤ := 1 - 2*(if i ∈ D then 1 else 0)
  refine ⟨s, fun i => ?_, ?_⟩
  · by_cases h : i ∈ D <;> simp [s, h]
  · have hsum : (∑ i : ι, (if i ∈ D then (1:ℤ) else 0)) = k := by
      simp [hD]
    simp only [s, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, hc, Nat.cast_add, Nat.cast_one]
    omega

/-- The affine-plane translation matrix works over every odd finite field larger
than the odd modulus, including when its characteristic divides the modulus. -/
theorem of_field {ℓ : ℕ} (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hℓ : Odd ℓ) (ht : ℓ < Fintype.card F) (hot : Odd (Fintype.card F)) :
    HadamardModular.HasMH ℓ (Fintype.card F * Fintype.card F) := by
  classical
  obtain ⟨s, hs, hsum⟩ := direction_signs (ι := Option F) ht hℓ hot (by simp)
  let z (i : Option F) : ZMod ℓ := s i
  have hz i : z i = 1 ∨ z i = -1 := by
    rcases hs i with h | h <;> simp [z, h]
  have htotal : ∑ i, z i = 1 := by
    simpa [z] using congrArg (fun n : ℤ => (n : ZMod ℓ)) hsum
  have hmatrix : HadamardModular.IsMH (HadamardLineDirections.signed z) :=
    ⟨HadamardLineDirections.sign_entries z hz htotal, fun i j hij => by
      simpa [hij] using HadamardLineDirections.gram z hz htotal i j⟩
  simpa using HadamardModular.hasMH_of_fintype hmatrix

/-- The prime-field specialization. -/
theorem of_odd_prime {ℓ t : ℕ} [Fact t.Prime] (hℓ : Odd ℓ) (ht : ℓ < t) (hot : Odd t) :
    HadamardModular.HasMH ℓ (t*t) := by
  simpa using of_field (ZMod t) hℓ (by simpa using ht) (by simpa using hot)

/-- An odd prime square realizes each nonzero square residue at an order
one modulo four, with its own prime-field sign matrix. -/
theorem odd_square_seed {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : Odd ℓ) {r : ZMod ℓ}
    (hr : r ≠ 0) (hs : IsSquare r) :
    ∃ t : ℕ, ℓ < t ∧ t.Prime ∧ (t*t) % 4 = 1 ∧
      ((t*t : ℕ) : ZMod ℓ) = r ∧ HadamardModular.HasMH ℓ (t*t) := by
  obtain ⟨a, ha⟩ := hs
  have hunit : IsUnit a := isUnit_iff_ne_zero.mpr (fun he => hr (by simp [ha, he]))
  obtain ⟨t, ht, hprime, hres⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit ℓ
  have : Fact t.Prime := ⟨hprime⟩
  have hot := hprime.odd_of_ne_two (by have := (Fact.out : Nat.Prime ℓ).two_le; omega)
  refine ⟨t, ht, hprime, ?_, by simpa [hres] using ha.symm, of_odd_prime hℓ ht hot⟩
  rw [Nat.mul_mod]
  obtain ⟨k, hk⟩ := hot
  have : t % 4 = 1 ∨ t % 4 = 3 := by omega
  rcases this with h | h <;> norm_num [h]

#print axioms of_odd_prime
#print axioms odd_square_seed

end HadamardSquareSeed
