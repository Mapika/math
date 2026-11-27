import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Counting the low bits of a natural-number mask

The table stores one four-bit population count for each possible byte.
The kernel checks every entry. Each recursive step then consumes eight
bits of the mask. The final partial byte ignores all bits above the
requested width.
-/

namespace HadamardMaskCheck

open scoped BigOperators

private def byteTable : ℕ :=
  0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

private def byteWeight (x : ℕ) : ℕ :=
  (byteTable >>> (4 * (x % 256))) % 16

private def byteSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => byteWeight x + byteSum k (x >>> 8)

/-- Number of set bits in positions zero through `n-1` of `x`. -/
def weight (n x : ℕ) : ℕ :=
  byteSum (n / 8) x + byteWeight ((x >>> (8 * (n / 8))) % 2^(n % 8))

private def total (n x : ℕ) : ℕ :=
  ∑ i : Fin n, (x.testBit i.val).toNat

private theorem split_total (m n x : ℕ) :
    total (m+n) x = total m x + total n (x >>> m) := by
  unfold total
  rw [Fin.sum_univ_add]
  simp [Nat.testBit_shiftRight]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem all_bytes : ∀ i : Fin 256, byteWeight i = total 8 i := by decide +kernel

private theorem byteWeight_eq (x : ℕ) : byteWeight x = total 8 x := by
  have result := all_bytes ⟨x % 256, Nat.mod_lt _ (by decide)⟩
  change byteWeight (x % 256) = total 8 (x % 256) at result
  have ht : total 8 (x % 256) = total 8 x := by
    unfold total
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg Bool.toNat (by
      simpa only [decide_eq_true i.isLt, Bool.true_and] using Nat.testBit_mod_two_pow x 8 i.val)
  simpa only [byteWeight, Nat.mod_mod, ht] using result

private theorem byteSum_eq (k x : ℕ) : byteSum k x = total (8*k) x := by
  induction k generalizing x with
  | zero => simp [byteSum, total]
  | succ k ih =>
    rw [show 8*(k+1) = 8 + 8*k by omega, split_total, byteSum, byteWeight_eq, ih]

private theorem partial_byte (n x : ℕ) (hn : n ≤ 8) :
    byteWeight (x % 2^n) = total n x := by
  rw [byteWeight_eq, show 8=n+(8-n) by omega, split_total]
  have lower : total n (x % 2^n) = total n x := by
    unfold total
    apply Finset.sum_congr rfl
    intro i _
    simp [Nat.testBit_mod_two_pow, i.isLt]
  have upper : (x % 2^n) >>> n = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))
  rw [lower, upper]
  simp [total]

/-- The executable population count equals the finite sum of the individual bits. -/
theorem sum_bits (n x : ℕ) : ∑ i : Fin n, (x.testBit i.val).toNat = weight n x := by
  change total n x = _
  unfold weight
  rw [byteSum_eq, partial_byte _ _ (by omega), ← split_total]
  congr 1
  omega

#print axioms sum_bits

end HadamardMaskCheck
