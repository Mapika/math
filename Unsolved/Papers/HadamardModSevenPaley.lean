import Unsolved.Papers.HadamardModSevenExtension
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Elementary orders and Paley's first construction modulo seven

The all-ones matrix works in residue zero, changing its diagonal signs works in
residue four, and Sylvester's block construction doubles every order. Paley's
quadratic-character construction gives order `q+1` for every prime `q ≡ 3 mod 4`.
The correlation proof uses the standard Jacobi sum of a nontrivial character
and its inverse.
-/

namespace HadamardModSeven
open scoped BigOperators

theorem base_zero (n : ℕ) (hn : n % 7 = 0) : HasMH n := by
  have hc : (n : ZMod 7) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hn)
  exact ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, fun i j _ => by simp [hc]⟩

theorem base_four (n : ℕ) (hn : n % 7 = 4) : HasMH n := by
  have hc : (n : ZMod 7) = 4 := (ZMod.natCast_eq_natCast_iff n 4 7).mpr hn
  let H : Matrix (Fin n) (Fin n) (ZMod 7) := fun i t => if t = i then -1 else 1
  refine ⟨H, fun i t => ?_, ?_⟩
  · by_cases he : t = i <;> simp [H, he]
  · intro i j hij
    have hdot (t : Fin n) : H i t * H j t =
        1 - (if t = i then 2 else 0) - (if t = j then 2 else 0) := by
      by_cases hi : t = i <;> by_cases hj : t = j <;>
        first | exact (hij (hi.symm.trans hj)).elim | norm_num [H, hi, hj, hij, hij.symm]
    simp_rw [hdot, Finset.sum_sub_distrib]
    norm_num [hc]

private def doubled {n : ℕ} (H : Matrix (Fin n) (Fin n) (ZMod 7)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 7)
  | .inl i, .inl t | .inl i, .inr t | .inr i, .inl t => H i t
  | .inr i, .inr t => -H i t

theorem double {n : ℕ} (h : HasMH n) : HasMH (2*n) := by
  obtain ⟨H, hH⟩ := h
  have hd : IsMH (doubled H) := by
    constructor
    · rintro (i | i) (t | t) <;> try exact hH.sign i t
      rcases hH.sign i t with hs | hs <;> simp [doubled, hs]
    · rintro (i | i) (j | j) hij
      · have hd := hH.orthogonal i j (fun he => hij (congrArg Sum.inl he))
        simp [Fintype.sum_sum_type, doubled, hd]
      · simp [Fintype.sum_sum_type, doubled, Finset.sum_neg_distrib]
      · simp [Fintype.sum_sum_type, doubled, Finset.sum_neg_distrib]
      · have hd := hH.orthogonal i j (fun he => hij (congrArg Sum.inr he))
        simp [Fintype.sum_sum_type, doubled, hd]
  simpa [two_mul] using hasMH_of_fintype hd

namespace Paley
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Two different translates of the ordinary quadratic character have
inner product `−1`, over the integers. -/
theorem character_correlation (hc : ringChar F ≠ 2) (i j : F) (hij : i ≠ j) :
    ∑ t, quadraticChar F (t-i) * quadraticChar F (t-j) = -1 := by
  let χ := quadraticChar F
  let a := j-i
  have ha : a ≠ 0 := sub_ne_zero.mpr hij.symm
  let e := (Equiv.mulLeft₀ a ha).trans (Equiv.addLeft i)
  have hχa : χ a ^ 2 = 1 := quadraticChar_sq_one ha
  have hχn : χ (-1) ^ 2 = 1 := quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
  have hJ := jacobiSum_nontrivial_inv (quadraticChar_ne_one (F := F) hc)
  rw [(quadraticChar_isQuadratic F).inv] at hJ
  change ∑ t, χ (t-i) * χ (t-j) = -1
  calc
    _ = ∑ u, χ (e u-i) * χ (e u-j) := (e.sum_comp (fun t => χ (t-i)*χ (t-j))).symm
    _ = ∑ u, χ (-1) * (χ u * χ (1-u)) := by
      apply Finset.sum_congr rfl
      intro u _
      have he₁ : e u-i = a*u := by change i+a*u-i = _; ring
      have he₂ : e u-j = (-1)*a*(1-u) := by change i+(j-i)*u-j = (-1)*(j-i)*(1-u); ring
      rw [he₁, he₂, map_mul, map_mul, map_mul]
      linear_combination (χ (-1) * χ u * χ (1-u)) * hχa
    _ = χ (-1) * jacobiSum χ χ := by rw [← Finset.mul_sum]; rfl
    _ = -1 := by rw [show jacobiSum χ χ = -χ (-1) from hJ]; linear_combination -hχn

/-- The Paley core sign sequence assigns minus one at zero. -/
def signSequence (t : F) : ℤ := if t = 0 then -1 else quadraticChar F t

theorem sign_values (t : F) : signSequence t = 1 ∨ signSequence t = -1 := by
  by_cases h : t = 0
  · simp [signSequence, h]
  · simpa [signSequence, h] using quadraticChar_dichotomy h

theorem sign_sum (hc : ringChar F ≠ 2) (i : F) : ∑ t, signSequence (t-i) = -1 := by
  have each (t : F) : signSequence (t-i) =
      quadraticChar F (t-i) - (if t = i then 1 else 0) := by
    by_cases h : t = i <;> simp [signSequence, h, sub_eq_zero]
  have hsum : ∑ t, quadraticChar F (t-i) = 0 :=
    ((Equiv.subRight i).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hc)
  simp_rw [each, Finset.sum_sub_distrib]
  rw [hsum]
  simp

theorem sign_correlation (hc : ringChar F ≠ 2) (h4 : Fintype.card F % 4 = 3)
    (i j : F) (hij : i ≠ j) :
    ∑ t, signSequence (t-i) * signSequence (t-j) = -1 := by
  have hneg := quadraticChar_neg_one_iff_not_isSquare.mpr
    (show ¬IsSquare (-1 : F) by simp [FiniteField.isSquare_neg_one_iff, h4])
  have flip : quadraticChar F (i-j) = -quadraticChar F (j-i) := by
    rw [show i-j = (-1)*(j-i) by ring, map_mul, hneg, neg_one_mul]
  have each (t : F) : signSequence (t-i) * signSequence (t-j) =
      quadraticChar F (t-i)*quadraticChar F (t-j) -
        (if t = i then quadraticChar F (i-j) else 0) -
        (if t = j then quadraticChar F (j-i) else 0) := by
    by_cases hi : t = i
    · subst t
      simp [signSequence, sub_eq_zero, hij]
    by_cases hj : t = j
    · subst t
      simp [signSequence, sub_eq_zero, hi]
    · simp [signSequence, sub_eq_zero, hi, hj]
  simp_rw [each, Finset.sum_sub_distrib]
  rw [character_correlation hc i j hij]
  simp [flip]

private def bordered : Matrix (Option F) (Option F) (ZMod 7)
  | some i, some t => (signSequence (t-i) : ZMod 7)
  | _, _ => 1

/-- Paley type I over any finite field of order three modulo four. -/
theorem field (hc : ringChar F ≠ 2) (h4 : Fintype.card F % 4 = 3) :
    HasMH (Fintype.card F + 1) := by
  have hb : IsMH (bordered (F := F)) := by
    constructor
    · intro i j
      cases i with
      | none => exact Or.inl rfl
      | some i =>
        cases j with
        | none => exact Or.inl rfl
        | some j =>
          rcases sign_values (j-i) with hs | hs
          · exact Or.inl (by simp [bordered, hs])
          · exact Or.inr (by simp [bordered, hs])
    · rintro (_ | i) (_ | j) hij
      · exact (hij rfl).elim
      · simp only [Fintype.sum_option, bordered, one_mul, ← Int.cast_sum, sign_sum hc]
        norm_num
      · simp only [Fintype.sum_option, bordered, mul_one, ← Int.cast_sum, sign_sum hc]
        norm_num
      · simp only [Fintype.sum_option, bordered, mul_one, ← Int.cast_mul, ← Int.cast_sum,
          sign_correlation hc h4 i j (fun he => hij (congrArg some he))]
        norm_num
  simpa using hasMH_of_fintype hb

end Paley

theorem paley (q : ℕ) [Fact q.Prime] (hq : q % 4 = 3) : HasMH (q+1) := by
  have hc : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  simpa using Paley.field hc (by simpa using hq)

theorem paley11 : HasMH 12 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact paley 11 rfl

theorem paley19 : HasMH 20 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  exact paley 19 rfl

theorem paley47 : HasMH 48 := by
  have : Fact (Nat.Prime 47) := ⟨by norm_num⟩
  exact paley 47 rfl

theorem paley67 : HasMH 68 := by
  have : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  exact paley 67 rfl

theorem paley107 : HasMH 108 := by
  have : Fact (Nat.Prime 107) := ⟨by norm_num⟩
  exact paley 107 rfl

theorem paley151 : HasMH 152 := by
  have : Fact (Nat.Prime 151) := ⟨by norm_num⟩
  exact paley 151 rfl

theorem paley163 : HasMH 164 := by
  have : Fact (Nat.Prime 163) := ⟨by norm_num⟩
  exact paley 163 rfl

theorem paley179 : HasMH 180 := by
  have : Fact (Nat.Prime 179) := ⟨by norm_num⟩
  exact paley 179 rfl

#print axioms base_zero
#print axioms base_four
#print axioms double
#print axioms paley

end HadamardModSeven
