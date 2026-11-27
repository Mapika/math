import Unsolved.Papers.HadamardMaskCheck

/-!
# Correlations of cyclic slices on a direct product

A mask for each point of an outer group specifies a sign function on the
product with a cyclic group. Each correlation is the sum of the signed dot
products of the translated slices. The same representation gives row sums.
-/

namespace HadamardProductMasks

open HadamardMaskCheck HadamardGoethalsSeidel
open scoped BigOperators

variable {O : Type*} {n m : ℕ}

/-- A group element picks its outer slice and the bit within that slice. -/
def signs (a : O → ℕ) (s : O × Fin n) : ZMod m := maskWord (a s.1) s.2

theorem isSign (a : O → ℕ) : ∀ s : O × Fin n, signs (m:=m) a s = 1 ∨ signs (m:=m) a s = -1 := by
  intro s
  unfold signs maskWord
  split <;> simp

variable [Fintype O] [AddCommGroup O] [NeZero n]

/-- Signed sum in the whole product. -/
def rowSum (n : ℕ) (a : O → ℕ) : ℤ := ∑ x, score n (a x) 0

omit [AddCommGroup O] [NeZero n] in
theorem sum_eq (a : O → ℕ) : ∑ s : O × Fin n, signs (m:=m) a s = (rowSum n a : ZMod m) := by
  simp only [Fintype.sum_prod_type, rowSum, Int.cast_sum]
  congr 1
  funext x
  simpa [signs,maskWord] using dot_eq_score m n (a x) 0

/-- Signed dot with a translate of the same word. -/
def shiftedDot (a : O → ℕ) (s : O × Fin n) : ℤ :=
  ∑ x, score n (a x) (rotate n (a (x+s.1)) s.2.val)

theorem corr_eq (a : O → ℕ) (s : O × Fin n) :
    corr (signs (m:=m) a) (signs a) s = (shiftedDot a s : ZMod m) := by
  simp only [corr, Fintype.sum_prod_type, shiftedDot, Int.cast_sum]
  congr 1
  funext x
  rw [← dot_eq_score]
  apply Finset.sum_congr rfl
  intro i _
  simp only [signs, Prod.fst_add, Prod.snd_add, maskWord, rotate_bit]

#print axioms corr_eq
#print axioms sum_eq

end HadamardProductMasks
