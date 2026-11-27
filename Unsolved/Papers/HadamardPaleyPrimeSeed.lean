import Mathlib.NumberTheory.LSeries.PrimesInAP
import Unsolved.Papers.HadamardModularSeeds
import Unsolved.Papers.HadamardPaleyTwo
import Unsolved.Papers.HadamardTensorScale

/-!
# Ordinary Paley seeds in prescribed progressions

Dirichlet's theorem supplies a prime in the class of `e*b0-1` modulo
`e*L`. The two choices `e=2,4` give Paley type II and type I,
respectively. In both cases the resulting matrix has order `4*b`.
-/

namespace HadamardPaleyPrimeSeed

open HadamardModular

/-- Both parities of the quarter-order work. For e=2 at an even
quarter-order we double a type-I matrix. -/
theorem choose_order_any {L e b0 : ℕ} (hL : 0 < L)
    (he : e = 2 ∨ e = 4) (hb : 0 < b0)
    (hc : (e*b0-1).Coprime L) :
    ∃ b : ℕ, 0 < b ∧ b ≡ b0 [MOD L] ∧ HasMH 0 (4*b) := by
  have hepos : 0 < e := by omega
  have heodd : Odd (e*b0-1) := by
    rcases he with rfl | rfl
    · exact ⟨b0-1, by omega⟩
    · exact ⟨2*b0-1, by omega⟩
  have hecop : (e*b0-1).Coprime e := by
    rcases he with rfl | rfl
    · exact Nat.coprime_two_right.mpr heodd
    · exact (Nat.coprime_two_right.mpr heodd).mul_right (Nat.coprime_two_right.mpr heodd)
  obtain ⟨q, hqgt, hq, hres⟩ := Nat.forall_exists_prime_gt_and_modEq (e*b0+2)
    (by positivity : e*L ≠ 0) (hecop.mul_right hc)
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (show e*b0-1 ≤ q by omega)).mp hres.symm
  let b := b0 + L*t
  have hbas : 0 < e*b0 := Nat.mul_pos hepos hb
  have hsum : q+1 = e*b := by
    dsimp [b]
    rw [Nat.mul_add, ← Nat.mul_assoc]
    omega
  refine ⟨b, by dsimp [b]; omega, ?_, ?_⟩
  · simp [b, Nat.ModEq]
  · have : Fact q.Prime := ⟨hq⟩
    rcases he with rfl | rfl
    · by_cases hfour : q%4 = 1
      · have H := HadamardPaleyTwo.prime_power (m := 0) q 1 (by omega)
          (by decide) (by simpa using hfour)
        simpa [pow_one, hsum, ← Nat.mul_assoc] using H
      · have H := binary_lift (paley (m:=0) q (by omega)) 1
        simpa only [pow_one,mul_zero,hsum,← Nat.mul_assoc] using H
    · rw [← hsum]
      exact paley q (by omega)

theorem choose_order {L e b0 : ℕ} (hL : 0 < L) (_h2 : 2 ∣ L)
    (he : e = 2 ∨ e = 4) (hb : 0 < b0) (_ho : Odd b0) (hc : (e*b0-1).Coprime L) :
    ∃ b : ℕ, 0 < b ∧ b ≡ b0 [MOD L] ∧ HasMH 0 (4*b) :=
  choose_order_any hL he hb hc

#print axioms choose_order_any
#print axioms choose_order

end HadamardPaleyPrimeSeed
