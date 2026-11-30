import Unsolved.Papers.HadamardModularExtension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
STATUS: PARTIAL

# Recover the column Gram congruence at order 34 modulo nine

Since 4·34 is one modulo nine, the scaled transpose is a right inverse
over the residue ring. It is therefore also a left inverse. This supplies
the column hypothesis for the obstruction in hadamard_mod_18_order34.md.
-/

namespace HadamardMod18Transpose34

private theorem swap {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ)
    (gram : ∀ i j, (H*H.transpose) i j ≡ (if i=j then (34:ℤ) else 0) [ZMOD 9]) :
    ∀ i j, (H.transpose*H) i j ≡ (if i=j then (34:ℤ) else 0) [ZMOD 9] := by
  let A : Matrix ι ι (ZMod 9) := fun i j => H i j
  have h34 : (4:ZMod 9)*34=1 := by decide
  have eq : A*A.transpose = (34:ZMod 9) • (1:Matrix ι ι (ZMod 9)) := by
    ext i j
    have g := (ZMod.intCast_eq_intCast_iff _ _ 9).mpr (gram i j)
    change (∑ k, (H i k:ZMod 9)*(H j k:ZMod 9)) = _
    by_cases h : i=j <;> simpa [Matrix.mul_apply,Matrix.one_apply,h] using g
  have left : A*((4:ZMod 9) • A.transpose)=1 := by
    rw [Matrix.mul_smul,eq,smul_smul,h34,one_smul]
  have right : ((4:ZMod 9) • A.transpose)*A=1 := mul_eq_one_comm.mp left
  rw [Matrix.smul_mul] at right
  have swapped := congrArg (fun B : Matrix ι ι (ZMod 9) => (34:ZMod 9) • B) right
  simp only [smul_smul,mul_comm (34:ZMod 9) 4,h34,one_smul] at swapped
  intro i j
  apply (ZMod.intCast_eq_intCast_iff _ _ 9).mp
  have g := congrArg (fun B : Matrix ι ι (ZMod 9) => B i j) swapped
  change (A.transpose*A) i j = _ at g
  change (∑ k, (H k i:ZMod 9)*(H k j:ZMod 9)) = _ at g
  by_cases h : i=j <;> simpa [Matrix.mul_apply,Matrix.one_apply,h] using g

theorem transpose_gram (H : Matrix (Fin 34) (Fin 34) ℤ)
    (gram : ∀ i j, (H*H.transpose) i j ≡ (if i=j then (34:ℤ) else 0) [ZMOD 9]) :
    ∀ i j, (H.transpose*H) i j ≡ (if i=j then (34:ℤ) else 0) [ZMOD 9] :=
  swap H gram

#print axioms transpose_gram
end HadamardMod18Transpose34
