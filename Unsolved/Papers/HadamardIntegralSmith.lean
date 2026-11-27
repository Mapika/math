import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Determinant

/-!
An integral diagonal factorization with unimodular basis changes, for use
in the higher-valuation obstructions to modular Hadamard matrices.
-/

namespace HadamardIntegralSmith

private theorem equiv_det {n : ℕ} (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) :
    IsUnit (LinearMap.toMatrix' e.toLinearMap).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply LinearMap.isUnit_toMatrix'_iff.mpr
  exact (Module.End.isUnit_iff _).mpr e.bijective

/-- Use Smith bases of the image lattice and ambient lattice to diagonalize
a nonsingular integral matrix. No ordering or sign convention on the diagonal
is required. -/
theorem factor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    ∃ (U V : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ),
      IsUnit U.det ∧ IsUnit V.det ∧ (∀ i, d i ≠ 0) ∧ U*A = Matrix.diagonal d*V := by
  classical
  let f := Matrix.toLin' A
  let e := LinearEquiv.ofInjective f (Matrix.mulVec_injective_of_det_ne_zero hA)
  let std := Pi.basisFun ℤ (Fin n)
  let top := Submodule.smithNormalFormTopBasis std e.symm.finrank_eq
  let bot := Submodule.smithNormalFormBotBasis std e.symm.finrank_eq
  let d := Submodule.smithNormalFormCoeffs std e.symm.finrank_eq
  let v := e.trans bot.equivFun
  refine ⟨LinearMap.toMatrix' top.equivFun.toLinearMap, LinearMap.toMatrix' v.toLinearMap,
    d, equiv_det _, equiv_det _, Submodule.smithNormalFormCoeffs_ne_zero std _, ?_⟩
  have hcomp : top.equivFun.toLinearMap.comp f =
      (Matrix.toLin' (Matrix.diagonal d)).comp v.toLinearMap := by
    apply (bot.map e.symm).ext
    intro i
    have himage : f (e.symm (bot i)) = (bot i : Fin n → ℤ) :=
      congrArg Subtype.val (e.apply_symm_apply (bot i))
    rw [Module.Basis.map_apply, LinearMap.comp_apply, himage]
    change top.equivFun (bot i : Fin n → ℤ) =
      (Matrix.diagonal d).mulVec (bot.equivFun (e (e.symm (bot i))))
    rw [e.apply_symm_apply, show (bot i : Fin n → ℤ) = d i • top i from
      Submodule.smithNormalFormBotBasis_def std _ i, map_smul]
    ext j
    by_cases hij : i = j
    · subst j
      simp [Matrix.mulVec_diagonal]
    · simp [Matrix.mulVec_diagonal, Finsupp.single_eq_of_ne (Ne.symm hij)]
  simpa only [LinearMap.toMatrix'_comp, f, LinearMap.toMatrix'_toLin'] using
    congrArg LinearMap.toMatrix' hcomp

#print axioms factor

end HadamardIntegralSmith
