import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The square-root estimate for a shifted quadratic character

Reindexing by multiplication by two turns the sum into a Jacobi sum.
The nontrivial case uses the Jacobi product identity. A principal first
character or an inverse pair gives norm one.
-/

namespace HadamardShiftedJacobi
open scoped BigOperators

/-- The quadratic character with complex values, including zero at zero. -/
noncomputable def quad (ℓ : ℕ) [Fact ℓ.Prime] : MulChar (ZMod ℓ) ℂ :=
  (quadraticChar (ZMod ℓ)).ringHomComp (Int.castRingHom ℂ)

variable {F : Type*} [Field F] [Fintype F]

private theorem norm_unit (χ : MulChar F ℂ) {x : F} (hx : x ≠ 0) : ‖χ x‖=1 := by
  classical
  let u := Units.mk0 x hx
  exact Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)

private theorem jacobi_bound (ψ χ : MulChar F ℂ) (hχ : χ ≠ 1) (hF : ringChar ℂ ≠ ringChar F) :
    ‖jacobiSum ψ χ‖ ≤ Real.sqrt (Fintype.card F : ℝ) := by
  have h1 : (1:ℝ) ≤ Real.sqrt (Fintype.card F : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F))
  by_cases hψ : ψ=1
  · rw [hψ,jacobiSum_one_nontrivial hχ]; simpa using h1
  by_cases hp : ψ*χ=1
  · rw [eq_inv_of_mul_eq_one_right hp,jacobiSum_nontrivial_inv hψ,norm_neg]
    simpa [norm_unit ψ (neg_ne_zero.mpr (one_ne_zero' F))] using h1
  have he := jacobiSum_mul_jacobiSum_inv hF hψ hχ hp
  have hconj : jacobiSum ψ⁻¹ χ⁻¹ = star (jacobiSum ψ χ) := by
    simp only [jacobiSum,star_sum,star_mul',MulChar.star_apply']
  rw [hconj] at he
  have hn := congrArg norm he
  simp only [norm_mul,norm_star,Complex.norm_natCast] at hn
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by rw [pow_two,hn])

/-- Uniform shifted Jacobi bound for all first characters, including the principal one. -/
theorem norm_sum_le {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (ψ : MulChar (ZMod ℓ) ℂ) :
    ‖∑ u : (ZMod ℓ)ˣ, ψ (u : ZMod ℓ) * quad ℓ (2 - (u : ZMod ℓ))‖ ≤ Real.sqrt (ℓ : ℝ) := by
  have hc : ringChar (ZMod ℓ) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hℓ
  have h2 : (2 : ZMod ℓ) ≠ 0 := Ring.two_ne_zero hc
  let f (x : ZMod ℓ) := ψ x * quad ℓ (2-x)
  have hunits : (∑ u : (ZMod ℓ)ˣ, f u) = ∑ x, f x := by
    apply Fintype.sum_of_injective Units.val Units.val_injective _ _ _ (fun _ => rfl)
    intro x hx
    have hz : x=0 := by
      by_contra h
      exact hx ⟨Units.mk0 x h,rfl⟩
    simp [hz,f,ψ.map_zero]
  have hsum : (∑ x, f x) = (ψ 2 * quad ℓ 2) * jacobiSum ψ (quad ℓ) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ (2:ZMod ℓ) h2) f,jacobiSum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    change ψ (2*x) * quad ℓ (2-2*x) = _
    rw [show (2:ZMod ℓ)-2*x=2*(1-x) by ring,map_mul,map_mul]
    ring
  have hχ := (MulChar.ringHomComp_ne_one_iff (f:=Int.castRingHom ℂ) Int.cast_injective).mpr
    (quadraticChar_ne_one hc)
  change ‖∑ u : (ZMod ℓ)ˣ, f u‖ ≤ _
  rw [hunits,hsum,norm_mul,norm_mul,norm_unit ψ h2,norm_unit (quad ℓ) h2,one_mul,one_mul]
  have hF : ringChar ℂ ≠ ringChar (ZMod ℓ) := by
    simp [ZMod.ringChar_zmod_n,Ne.symm (Fact.out : ℓ.Prime).ne_zero]
  simpa using jacobi_bound ψ (quad ℓ) hχ hF

#print axioms norm_sum_le

end HadamardShiftedJacobi
