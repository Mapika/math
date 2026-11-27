import Unsolved.Papers.HadamardMod128Reduction
import Unsolved.Papers.HadamardMod128CensusExtra
import Unsolved.Papers.HadamardTensorScale
import Unsolved.Papers.HadamardMod128CensusPairs

/-!
# A modulus-128 Hadamard matrix at every multiple of four

Problem 10 of Egan, Kotsireas, London and Ó Catháin asks for an integer
sign matrix with Gram matrix congruent to the scalar matrix nI modulo 128
at each positive order divisible by four (https://arxiv.org/html/2610.27175v2#S5.SS4).
The finite reduction previously used ordinary Hadamard existence at 64
orders. The two catalogues here supply explicit witnesses at all 64. The
integer congruence below follows the survey directly. See `docs/proofs.md`.

Kline’s Theorem E (21 November 2026) gives every sufficiently large
multiple of four at modulus 128. The theorem below also covers the
finite range.
https://doi.org/10.5281/zenodo.24421216
-/

namespace HadamardMod128
open HadamardModular
open scoped BigOperators

set_option maxRecDepth 10000 in
private theorem finite_cover :
    HadamardMod128Reduction.ordinaryOrders.all (fun n =>
      decide (n ∈ HadamardMod128CensusExtra.orders ∨ n ∈ HadamardMod128CensusPairs.orders)) = true := by
  decide +kernel

private theorem seed (n : ℕ) (hn : n ∈ HadamardMod128Reduction.ordinaryOrders) :
    HasMH 128 n := by
  rcases of_decide_eq_true (List.all_eq_true.mp finite_cover n hn) with h | h
  · exact HadamardMod128CensusExtra.certified n h
  · exact HadamardMod128CensusPairs.certified n h

/-- The residue-ring form, including the empty matrix at order zero. -/
theorem all_multiples_of_four (n : ℕ) (hn : 4 ∣ n) : HasMH 128 n := by
  cases n with
  | zero =>
    refine ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k => exact HadamardMod128Reduction.all_orders_of_modular_inputs seed _ (by omega) hn

/-- Problem 10 in integer arithmetic. Every matrix entry is a sign and
the Gram matrix reduces entrywise to nI modulo 128. -/
theorem problem_ten (n : ℕ) (hn : 4 ∣ n) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, (H * H.transpose) i j ≡ (if i = j then (n : ℤ) else 0) [ZMOD 128] :=
  (hasMH_iff_integer 128 n).mp (all_multiples_of_four n hn)

/-- The classical three-row divisibility obstruction for a multiple-of-four modulus. -/
theorem four_dvd_of_three_rows {m n : ℕ} (hm : 4 ∣ m) (hn : 3 ≤ n) (H : HasMH m n) : 4 ∣ n := by
  obtain ⟨A, hA⟩ := H
  let f := ZMod.castHom hm (ZMod 4)
  let B (i j : Fin n) := f (A i j)
  have sign (i j) : B i j = 1 ∨ B i j = -1 := by
    rcases hA.sign i j with h|h
    · exact Or.inl (by simp [B,h])
    · exact Or.inr (by simp [B,h])
  have dot (i j) (hij : i ≠ j) : ∑ k, B i k * B j k = 0 := by
    simpa [B] using congrArg f (hA.orthogonal i j hij)
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have col (k) : (1 : ZMod 4) + B a k * B b k + B a k * B c k + B b k * B c k = 0 := by
    rcases sign a k with h₁|h₁ <;> rcases sign b k with h₂|h₂ <;>
      rcases sign c k with h₃|h₃ <;> rw [h₁,h₂,h₃] <;> decide
  have hab : a ≠ b := by intro e; have := congrArg Fin.val e; simp [a,b] at this
  have hac : a ≠ c := by intro e; have := congrArg Fin.val e; simp [a,c] at this
  have hbc : b ≠ c := by intro e; have := congrArg Fin.val e; simp [b,c] at this
  have zero := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun k _ => col k)
  have hn0 : (n : ZMod 4) = 0 := by
    simpa [Finset.sum_add_distrib, dot a b hab, dot a c hac, dot b c hbc] using zero
  exact (ZMod.natCast_eq_zero_iff n 4).mp hn0

/-- All possible orders, using the classical necessity above and the all-order construction. -/
theorem order_spectrum (n : ℕ) : HasMH 128 n ↔ n = 1 ∨ n = 2 ∨ 4 ∣ n := by
  constructor
  · intro h
    by_cases hn : 3 ≤ n
    · exact Or.inr (Or.inr (four_dvd_of_three_rows (by decide) hn h))
    · omega
  · rintro (rfl|rfl|h)
    · refine ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, ?_⟩
      decide +kernel
    · let A : Matrix (Fin 2) (Fin 2) (ZMod 128) := !![1,1;1,-1]
      refine ⟨A, ?_, by decide +kernel⟩
      intro i j
      fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl
    · exact all_multiples_of_four n h

/-- Modulus 2^(r+7) works at every order divisible by 4 times 2^r. -/
theorem power_of_two_moduli (r n : ℕ) (hn : 2^r*4 ∣ n) : HasMH (2^(r+7)) n := by
  obtain ⟨k,rfl⟩ := hn
  have base := all_multiples_of_four (4*k) (dvd_mul_right 4 k)
  simpa only [pow_add, show (2:ℕ)^7 = 128 by decide, Nat.mul_assoc] using binary_lift base r

#print axioms power_of_two_moduli
#print axioms order_spectrum
#print axioms all_multiples_of_four
#print axioms problem_ten

end HadamardMod128
