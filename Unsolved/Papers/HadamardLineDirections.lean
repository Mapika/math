import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

/-!
# Signed directions of a finite affine plane

Assign signs to the directions of a finite field plane. When their sum
is one in the coefficient ring, the resulting translation matrix has
sign entries and Gram matrix equal to the plane order times the identity.
This supplies odd square-order seeds for modular Hadamard matrices.
-/

namespace HadamardLineDirections

open scoped BigOperators
variable {F R : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing R]

/-- A level set fixes an affine line of the indicated direction. -/
def level : Option F → F × F → F
  | none, x => x.1
  | some a, x => x.2 - a * x.1

omit [Fintype F] [DecidableEq F] in
private theorem intersect {l m : Option F} (h : l ≠ m) (s t : F) :
    ∃! z : F × F, level l z = s ∧ level m z = t := by
  cases l with
  | none =>
    cases m with
    | none => contradiction
    | some b =>
      refine ⟨(s,t+b*s), ⟨rfl, by simp [level]⟩, ?_⟩
      rintro ⟨u,v⟩ ⟨hu,hv⟩
      change u = s at hu
      change v-b*u=t at hv
      subst u
      exact Prod.ext rfl (by simpa using (sub_eq_iff_eq_add.mp hv))
  | some a =>
    cases m with
    | none =>
      refine ⟨(t,s+a*t), ⟨by simp [level], rfl⟩, ?_⟩
      rintro ⟨u,v⟩ ⟨hv,hu⟩
      change u = t at hu
      change v-a*u=s at hv
      subst u
      exact Prod.ext rfl (by simpa using (sub_eq_iff_eq_add.mp hv))
    | some b =>
      have hba : b-a ≠ 0 := sub_ne_zero.mpr (fun e => h (congrArg some e.symm))
      let u₀ := (s-t)/(b-a)
      have hu₀ : u₀*(b-a) = s-t := div_mul_cancel₀ _ hba
      refine ⟨(u₀,s+a*u₀), ⟨by simp [level], ?_⟩, ?_⟩
      · change s+a*u₀-b*u₀=t
        linear_combination -hu₀
      · rintro ⟨u,v⟩ ⟨hs,ht⟩
        change v-a*u=s at hs
        change v-b*u=t at ht
        have hu : u=u₀ := (eq_div_iff hba).mpr (by linear_combination hs-ht)
        subst u
        exact Prod.ext rfl (by simpa using (sub_eq_iff_eq_add.mp hs))

omit [Fintype F] in
theorem unique_direction (x y : F × F) (h : x ≠ y) :
    ∃! l : Option F, level l x = level l y := by
  by_cases hx : x.1=y.1
  · refine ⟨none,hx,?_⟩
    rintro (_ | a) ha
    · rfl
    · change x.2-a*x.1=y.2-a*y.1 at ha
      exact (h (Prod.ext hx (by rwa [hx,sub_left_inj] at ha))).elim
  · have hn := sub_ne_zero.mpr hx
    let a := (x.2-y.2)/(x.1-y.1)
    have ha : a*(x.1-y.1)=x.2-y.2 := div_mul_cancel₀ _ hn
    refine ⟨some a, ?_, ?_⟩
    · change x.2-a*x.1=y.2-a*y.1
      linear_combination -ha
    · rintro (_ | b) hb
      · exact (hx hb).elim
      · apply congrArg some
        apply (eq_div_iff hn).mpr
        change x.2-b*x.1=y.2-b*y.1 at hb
        linear_combination -hb

/-- The matrix is constant on every nonzero direction from each row point. -/
def signed (s : Option F → R) (x y : F × F) : R :=
  ∑ l, if level l x = level l y then s l else 0

theorem sign_entries (s : Option F → R) (hs : ∀ l, s l=1 ∨ s l= -1)
    (hσ : ∑ l, s l = 1) (x y : F × F) :
    signed s x y = 1 ∨ signed s x y = -1 := by
  by_cases h : x=y
  · subst y; left; simpa [signed] using hσ
  · obtain ⟨l, hl, huniq⟩ := unique_direction x y h
    have e (m : Option F) : level m x = level m y ↔ m = l :=
      ⟨huniq m, fun eq => eq ▸ hl⟩
    simpa [signed,e] using hs l

theorem size_line (l : Option F) (s : F) :
    ∑ z : F × F, (if level l z = s then (1:R) else 0) = Fintype.card F := by
  rw [Fintype.sum_prod_type]
  cases l with
  | none =>
    rw [Finset.sum_comm]
    have one : (∑ x : F, if x=s then (1:R) else 0) = 1 := by simp
    change (∑ _y : F, ∑ x : F, if x=s then (1:R) else 0) = _
    rw [one]
    simp
  | some a => simp [level,sub_eq_iff_eq_add]

theorem corr (l m : Option F) (x y : F × F) :
    ∑ z : F × F, (if level l z = level l x ∧ level m z = level m y then (1:R) else 0) =
      if l=m then (if level l x=level l y then (Fintype.card F:R) else 0) else 1 := by
  by_cases h : l=m
  · subst m
    by_cases he : level l x=level l y
    · simpa [he] using (size_line (R:=R) l (level l y))
    · have hn (z : F × F) : ¬(level l z=level l x ∧ level l z=level l y) :=
        fun hz => he (hz.1.symm.trans hz.2)
      simp [he,hn]
  · obtain ⟨pt,hpt,hu⟩ := intersect h (level l x) (level m y)
    have e (z : F × F) : (level l z=level l x ∧ level m z=level m y) ↔ z=pt :=
      ⟨hu z,fun eq => eq ▸ hpt⟩
    simp [e,h]

private theorem diagonal_count (x y : F × F) :
    ∑ l : Option F, (if level l x = level l y then (1:R) else 0) =
      1 + if x=y then (Fintype.card F:R) else 0 := by
  by_cases h : x=y
  · subst y; simp [add_comm]
  · obtain ⟨l,hl,huniq⟩ := unique_direction x y h
    have e (m : Option F) : level m x = level m y ↔ m = l :=
      ⟨huniq m, fun eq => eq ▸ hl⟩
    simp [h,e]

private theorem swap_triple {Z I : Type*} [Fintype Z] [Fintype I] (f : Z → I → I → R) :
    (∑ z, ∑ l, ∑ m, f z l m) = ∑ l, ∑ m, ∑ z, f z l m := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]

/-- The affine-plane sign matrix satisfies the full Gram identity in the
coefficient ring whenever the sum of its direction signs is one there. -/
theorem gram (s : Option F → R) (hs : ∀ l, s l=1 ∨ s l= -1)
    (hσ : ∑ l, s l = 1) (x y : F × F) :
    ∑ z, signed s x z * signed s y z =
      if x=y then ((Fintype.card F:R) * Fintype.card F) else 0 := by
  let t : R := Fintype.card F
  let entry (l : Option F) (a b : F × F) : R := if level l a = level l b then s l else 0
  have pair (l m : Option F) :
      ∑ z, entry l x z * entry m y z = s l*s m +
        if m=l then t*(if level l x=level l y then 1 else 0)-1 else 0 := by
    have term (z : F × F) : entry l x z * entry m y z =
        (s l*s m) * (if level l z=level l x ∧ level m z=level m y then 1 else 0) := by
      by_cases hx : level l x=level l z <;> by_cases hy : level m y=level m z <;>
        simp [entry,hx,hy,eq_comm]
    rw [Finset.sum_congr rfl (fun z _ => term z),← Finset.mul_sum,corr]
    by_cases hm : l=m
    · subst m
      have hsq : s l*s l = 1 := by rcases hs l with h | h <;> simp [h]
      by_cases he : level l x=level l y <;> simp [he,t,hsq]
    · simp [hm,Ne.symm hm]
  calc
    _ = ∑ z, ∑ l, ∑ m, entry l x z * entry m y z := by
      simp only [signed,entry,Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ l, ∑ m, ∑ z, entry l x z * entry m y z := swap_triple _
    _ = (∑ l, s l)*(∑ m, s m) + t*(∑ l, if level l x=level l y then 1 else 0)
          - (Fintype.card (Option F):R) := by
      simp only [pair,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
          Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,Finset.sum_const,
          Finset.card_univ,nsmul_eq_mul,mul_one]
      ring
    _ = _ := by
      rw [hσ,diagonal_count]
      by_cases h : x=y <;> simp [h,t,Fintype.card_option] <;> ring

#print axioms sign_entries
#print axioms gram

end HadamardLineDirections
