import Unsolved.Papers.HadamardWilsonData

/-!
STATUS: PARTIAL

# The quadratic-character weighing matrix on projective space

The two level counts follow from rank–nullity. The two characters are
orthogonal on the full vector space and their product is invariant under
rescaling, so they are also orthogonal on projective representatives.
-/

namespace HadamardWilsonBrouwer

open HadamardProjectiveDesign Projectivization
open scoped HadamardProjectiveDesign BigOperators LinearAlgebra.Projectivization

private theorem sum_on_fibers {F V W : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] [AddCommGroup W] [Module F W] [Fintype W]
    (T : V →ₗ[F] W) (hs : Function.Surjective T) (f : W → ℤ) :
    ∑ x, f (T x) = (Fintype.card F:ℤ)^(Module.finrank F (LinearMap.ker T)) * ∑ w,f w := by
  classical
  choose lift hl using hs
  let e : W × LinearMap.ker T ≃ V := {
    toFun := fun ⟨w,a⟩ => lift w + a
    invFun := fun x => ⟨T x, x-lift (T x), by simp [hl]⟩
    left_inv := by rintro ⟨w,a,ha⟩; change T a=0 at ha; simp [ha,hl]
    right_inv := by intro x; simp }
  have app (z : W × LinearMap.ker T) : T (e z) = z.1 := by
    rcases z with ⟨w,a,ha⟩
    change T (lift w + a) = _
    change T a=0 at ha
    simp [hl,ha]
  rw [← e.sum_comp (fun x => f (T x)), Fintype.sum_prod_type]
  simp only [app,Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Module.card_eq_pow_finrank (K:=F) (V:=LinearMap.ker T), Nat.cast_pow]

variable {q s : ℕ} [Fact q.Prime]

private abbrev form : LinearMap.BilinForm (ZMod q) (Vec q s) := dotProductBilin _ _
private noncomputable abbrev lev (i : Dirs q s) : Vec q s →ₗ[ZMod q] ZMod q := form i.rep

private theorem nd : (form (q:=q) (s:=s)).Nondegenerate :=
  ⟨fun x h => dotProduct_eq_zero x h,fun x h => dotProduct_eq_zero x (fun y => (dotProduct_comm x y).trans (h y))⟩

private theorem single_count (i : Dirs q s) (f : ZMod q → ℤ) :
    ∑ x, f (lev i x) = (q:ℤ)^(s+1) * ∑ z,f z := by
  have hker : LinearMap.ker (lev i) = form.orthogonal i.submodule := by
    ext x
    change lev i x = 0 ↔ i.submodule ≤ (form.flip x).ker
    rw [i.submodule_eq,Submodule.span_le]
    simp
  have rank : Module.finrank (ZMod q) (LinearMap.ker (lev i)) = s+1 := by
    rw [hker,LinearMap.BilinForm.finrank_orthogonal nd,i.finrank_submodule]
    simp [Vec]
  have onto : Function.Surjective (lev i) := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have h := (lev i).finrank_range_add_finrank_ker
    simp [rank,Vec] at h ⊢
    omega
  simpa [rank] using sum_on_fibers (lev i) onto f

private theorem pair_count_vec (i j : Dirs q s) (hij : i ≠ j) (f g : ZMod q → ℤ) :
    ∑ x, f (lev i x) * g (lev j x) = (q:ℤ)^s * (∑ a,f a) * ∑ b,g b := by
  classical
  let T := (lev i).prod (lev j)
  let W := Submodule.span (ZMod q) ({i.rep,j.rep} : Set (Vec q s))
  have hker : LinearMap.ker T = form.orthogonal W := by
    ext x
    change (lev i x, lev j x) = 0 ↔ W ≤ (form.flip x).ker
    rw [Submodule.span_le]
    simp [Set.insert_subset_iff,Prod.ext_iff,form,lev]
  have hreps : i.rep ≠ j.rep := by
    intro h; apply hij; rw [← i.mk_rep, ← j.mk_rep]; congr
  have dim : Module.finrank (ZMod q) W = 2 := by
    simpa [W,hreps] using finrank_span_set_eq_card (i.linearIndepOn_pair j)
  have rank : Module.finrank (ZMod q) (LinearMap.ker T) = s := by
    rw [hker,LinearMap.BilinForm.finrank_orthogonal nd,dim]
    simp [Vec]
  have onto : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have h := T.finrank_range_add_finrank_ker
    simp [rank,Vec] at h ⊢
    omega
  have h := sum_on_fibers T onto (fun z => f z.1 * g z.2)
  simpa [T,rank,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,mul_assoc] using h

private noncomputable def ray (a : Dirs q s × (ZMod q)ˣ) : {x : Vec q s // x≠0} :=
  ⟨a.2 • a.1.rep, by exact smul_ne_zero a.2.ne_zero a.1.rep_nonzero⟩

private theorem ray_point (i : Dirs q s) (a : (ZMod q)ˣ) :
    mk (ZMod q) (ray (i,a)).1 (ray (i,a)).2 = i := by
  rw [← i.mk_rep]
  apply (mk_eq_mk_iff _ _ _ _ _).2
  exact ⟨a,by simp [ray]⟩

private theorem ray_bijective : Function.Bijective (ray (q:=q) (s:=s)) := by
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ e
    have p := congrArg (fun x : {x : Vec q s // x≠0} => mk (ZMod q) x.1 x.2) e
    simp only [ray_point] at p
    subst j
    have h := congrArg Subtype.val e
    change (a:ZMod q) • i.rep = (b:ZMod q) • i.rep at h
    simp [(Units.ext (smul_left_injective _ i.rep_nonzero h) : a=b)]
  · rintro ⟨x,hx⟩
    obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep (ZMod q) x hx
    refine ⟨⟨mk (ZMod q) x hx,a⁻¹⟩,Subtype.ext ?_⟩
    change a⁻¹ • (mk (ZMod q) x hx).rep = x
    rw [←ha,inv_smul_smul]

private theorem projective_sum (f : Vec q s → ℤ) (hz : f 0 = 0)
    (hscale : ∀ (a : (ZMod q)ˣ) (x), f (a • x) = f x) :
    ∑ x, f x = (Fintype.card (ZMod q)ˣ:ℤ) * ∑ i : Dirs q s, f i.rep := by
  classical
  let e := Equiv.ofBijective (ray (q:=q) (s:=s)) ray_bijective
  have hsub := Fintype.sum_subtype_add_sum_subtype (fun x : Vec q s => x≠0) f
  have hzero : ∑ x : {v : Vec q s // ¬v≠0}, f x.1 = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [show x.1=0 by simpa using x.property]; exact hz
  rw [hzero,add_zero] at hsub
  rw [← hsub, ← e.sum_comp (fun x => f x.1),Fintype.sum_prod_type]
  simp [e,ray,hscale,← Finset.mul_sum]

private theorem orth_level (i t : Dirs q s) : i.orthogonal t ↔ lev i t.rep=0 := by
  conv_lhs => rw [← i.mk_rep, ← t.mk_rep]
  exact orthogonal_mk _ _

/-- Projective directions and vector levels for every odd prime field. -/
noncomputable def geometry (q s : ℕ) [Fact q.Prime] (hchar : q ≠ 2) : Geometry q s := by
  classical
  let c (i t : Dirs q s) := quadraticChar (ZMod q) (lev i t.rep)
  have hz (i t : Dirs q s) : c i t = 0 ↔ i.orthogonal t := by
    rw [orth_level]
    exact quadraticChar_eq_zero_iff
  refine ⟨fun i => lev i,c,?_,single_count,pair_count_vec,?_,?_,?_⟩
  · intro i t
    by_cases h : lev i t.rep=0
    · left; exact quadraticChar_eq_zero_iff.mpr h
    · right; exact quadraticChar_dichotomy h
  · intro i
    simp_rw [hz,Finset.sum_boole, ← Fintype.card_subtype,Nat.card_eq_fintype_card.symm,
      row_count,ZMod.card]
  · intro i j hij
    simp_rw [hz,Finset.sum_boole,← Fintype.card_subtype,Nat.card_eq_fintype_card.symm,
      pair_count i j hij,ZMod.card,Nat.add_sub_cancel]
  · intro i j hij
    let χ := quadraticChar (ZMod q)
    let f (x : Vec q s) := χ (lev i x) * χ (lev j x)
    have z : ∑ x, f x = 0 := by
      have e := pair_count_vec i j hij χ χ
      have hχ : ∑ z, χ z=0 := quadraticChar_sum_zero (by simpa only [ZMod.ringChar_zmod_n] using hchar)
      simpa [f,hχ] using e
    have hs : ∀ (a : (ZMod q)ˣ) x, f (a • x)=f x := by
      intro a x
      change f ((a:ZMod q) • x)=_
      simp only [f,map_smul,smul_eq_mul,map_mul]
      have hh : χ a ^ 2=1 := quadraticChar_sq_one a.ne_zero
      linear_combination (χ (lev i x) * χ (lev j x)) * hh
    have e := projective_sum f (by simp only [f,map_zero]; rw [show χ 0=0 from quadraticChar_zero]; simp) hs
    rw [z] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (by positivity)

#print axioms geometry
end HadamardWilsonBrouwer
