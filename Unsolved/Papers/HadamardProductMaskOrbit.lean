import Unsolved.Papers.HadamardProductMasks
import Unsolved.Papers.HadamardMaskOrbit

/-!
# Symmetry in the cyclic coordinate of a sliced product mask

If a unit fixes each slice, multiplying the last displacement coordinate by
that unit preserves the full integer correlation.
-/

namespace HadamardProductMasks

open HadamardMaskCheck HadamardGoethalsSeidel
open scoped BigOperators

variable {O : Type*} [Fintype O] [AddCommGroup O] {n : ℕ} [NeZero n]

theorem shiftedDot_mul (a : O → ℕ) (g h : Fin n) (hinv : g*h=1)
    (hw : ∀ x (i : Fin n), (a x).testBit (g*i).val = (a x).testBit i.val)
    (b : O) (z : Fin n) : shiftedDot a (b,g*z) = shiftedDot a (b,z) := by
  have inv (x : O) (i : Fin n) : (signs a (x,g*i) : ZMod 0) = signs a (x,i) := by
    simp only [signs, maskWord, hw]
  have he : corr (signs (m:=0) a) (signs a) (b,g*z) = corr (signs a) (signs a) (b,z) := by
    simp only [corr, Fintype.sum_prod_type]
    congr 1
    funext x
    rw [← (HadamardMaskOrbit.perm g h hinv).sum_comp (fun t => signs (m:=0) a (x,t) * signs a ((x,t)+(b,g*z)))]
    change (∑ t, signs (m:=0) a (x,g*t) * signs a (x+b,g*t+g*z)) = _
    simp only [← mul_add, inv, Prod.mk_add_mk]
  simp only [corr_eq] at he
  exact_mod_cast he

#print axioms shiftedDot_mul

end HadamardProductMasks
