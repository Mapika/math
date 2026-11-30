import Unsolved.Papers.HadamardModularExtension
import Mathlib.Data.Finset.Powerset

/-!
STATUS: PARTIAL

# A bordered triangular-graph family modulo eighteen

The index set consists of the empty set and the two-element subsets of a
set with d points. The signs are the parity characters of intersection.
-/

open scoped BigOperators
open Finset HadamardModular
namespace HadamardMod18Johnson

private theorem edge_sum {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) :
    2 * (∑ b ∈ s.powersetCard 2, ∏ x ∈ b, f x) =
      (∑ x ∈ s, f x)^2 - ∑ x ∈ s, (f x)^2 := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.powersetCard_eq_empty.mpr (by simp)]; simp
  | @insert a s ha ih =>
    have dis : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert a)) := by
      rw [Finset.disjoint_left]
      rintro b hb h
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
      exact ha ((Finset.mem_powersetCard.mp hb).1 (Finset.mem_insert_self ..))
    rw [Finset.powersetCard_succ_insert ha 1, Finset.sum_union dis, Finset.sum_image]
    · simp only [Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk]
      have ins (x : α) (hx : x ∈ s) :
          (∏ y ∈ insert a {x}, f y) = f a * f x := by
        rw [Finset.prod_insert (by simpa using (show a ≠ x from fun h => ha (h ▸ hx)))]
        simp
      rw [Finset.sum_congr rfl ins, ← Finset.mul_sum]
      simp [ha]; linarith [ih, sq_nonneg (f a)]
    · intro b hb c hc he
      have hnb : a ∉ b := fun h => ha ((Finset.mem_powersetCard.mp hb).1 h)
      have hnc : a ∉ c := fun h => ha ((Finset.mem_powersetCard.mp hc).1 h)
      simpa [hnb,hnc] using congrArg (fun t : Finset α => t.erase a) he

def labels (d : ℕ) : Finset (Finset (Fin d)) := insert ∅ (Finset.univ.powersetCard 2)
private lemma zero_not_edges (d : ℕ) : ∅ ∉ (Finset.univ : Finset (Fin d)).powersetCard 2 := by simp

private theorem diff_card {d : ℕ} (a b : ↥(labels d)) (hab : a ≠ b) :
    ((a.val \ b.val) ∪ (b.val \ a.val)).card = 2 ∨
    ((a.val \ b.val) ∪ (b.val \ a.val)).card = 4 := by
  have hh {v : ↥(labels d)} : v.val = ∅ ∨ v.val.card=2 := by
    simpa [labels] using v.property
  have ne : a.val ≠ b.val := fun he => hab (Subtype.ext he)
  rcases hh (v:=a) with h|h <;> rcases hh (v:=b) with q|q
  · exact (ne (h.trans q.symm)).elim
  · simp [h,q]
  · simp [q,h]
  · have hc : (a.val ∩ b.val).card < 2 := by
      by_contra! hc
      have ea := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁:=a.val) (s₂:=b.val)) (by omega)
      have eb := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁:=a.val) (s₂:=b.val)) (by omega)
      exact ne (ea.symm.trans eb)
    have dis : Disjoint (a.val \ b.val) (b.val \ a.val) := by
      simp only [Finset.disjoint_left, Finset.mem_sdiff]; tauto
    rw [Finset.card_union_of_disjoint dis, Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm b.val a.val]
    omega

private def eps {d : ℕ} (a : Finset (Fin d)) (x : Fin d) : ℤ :=
  if x ∈ a then -1 else 1

private def entry {d : ℕ} (a b : ↥(labels d)) : ℤ := ∏ x ∈ b.val, eps a.val x

private lemma sign_prod {α : Type*} [DecidableEq α] (s : Finset α) {f : α → ℤ}
    (h : ∀ x, f x = 1 ∨ f x = -1) : (∏ x ∈ s, f x) = 1 ∨ (∏ x ∈ s, f x) = -1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases h a with hp|hp <;> rcases ih with hq|hq <;> simp [hp,hq]

private theorem twice_gram {d : ℕ} (a b : ↥(labels d)) :
    2 * (∑ t, entry a t * entry b t) =
      2 + ((d : ℤ) - 2 * (((a.val \ b.val) ∪ (b.val \ a.val)).card : ℤ))^2 - d := by
  let S := (a.val \ b.val) ∪ (b.val \ a.val)
  have ep (x : Fin d) : eps a.val x * eps b.val x = eps S x := by
    by_cases ha : x ∈ a.val <;> by_cases hb : x ∈ b.val <;> simp [eps,S,ha,hb]
  have hprod (t : ↥(labels d)) : entry a t * entry b t = ∏ x ∈ t.val, eps S x := by
    simp only [entry, ← Finset.prod_mul_distrib, ep]
  rw [Finset.sum_congr rfl (fun t _ => hprod t), Finset.sum_coe_sort (labels d) (fun b => ∏ x ∈ b, eps S x)]
  simp only [labels, Finset.sum_insert (zero_not_edges d)]
  have he (x : Fin d) : eps S x = 1 - 2 * (if x ∈ S then 1 else 0 : ℤ) := by
    by_cases h : x ∈ S <;> simp [eps,h]
  have he2 (x : Fin d) : (eps S x)^2=1 := by by_cases h : x ∈ S <;> simp [eps,h]
  have hs : (∑ x : Fin d, eps S x) = (d : ℤ) - 2*S.card := by
    simp [he, Finset.sum_sub_distrib, mul_comm]
  have h := edge_sum (Finset.univ : Finset (Fin d)) (eps S)
  rw [hs] at h
  simp only [he2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  simp only [Finset.prod_empty]
  change _ = 2 + ((d : ℤ) - 2 * (S.card : ℤ))^2 - d
  linarith

/-- The triangular graph on the two-element subsets of `Fin d`, with
one all-positive border, gives a modular Hadamard matrix in both classes. -/
theorem family {d : ℕ} (hd : d % 36 = 6 ∨ d % 36 = 15) :
    HasMH 18 (d.choose 2 + 1) := by
  have hh : IsMH (fun (a b : ↥(labels d)) => (entry a b : ZMod 18)) := by
    constructor
    · intro a b
      have h (x : Fin d) : eps a.val x=1 ∨ eps a.val x= -1 := by
        by_cases hm : x ∈ a.val <;> simp [eps,hm]
      rcases sign_prod b.val h with h|h
      · exact Or.inl (by simp [entry,h])
      · exact Or.inr (by simp [entry,h])
    · intro a b hab
      let g : ℤ := ∑ t, entry a t * entry b t
      have hh := twice_gram a b
      change 2*g = _ at hh
      have hmod : (∑ t, entry a t * entry b t : ℤ) % 18 = 0 := by
        change g % 18 = 0
        have hd' : (d : ℤ) = 36*(d/36 : ℕ) + 6 ∨ (d : ℤ) = 36*(d/36 : ℕ) + 15 := by
          rcases hd with h|h
          · left; exact_mod_cast (show d=36*(d/36)+6 by omega)
          · right; exact_mod_cast (show d=36*(d/36)+15 by omega)
        rcases diff_card a b hab with h|h <;> rw [h] at hh <;> norm_num at hh <;>
          rcases hd' with h'|h' <;> rw [h'] at hh <;> ring_nf at hh <;> omega
      have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ t, entry a t * entry b t) 18).mpr
        ((Int.dvd_iff_emod_eq_zero).mpr hmod)
      simpa using hzero
  have hcard : Fintype.card ↥(labels d) = d.choose 2 + 1 := by
    rw [Fintype.card_coe, labels, Finset.card_insert_of_notMem (zero_not_edges d)]; simp
  rw [← hcard]; exact hasMH_of_fintype hh

theorem order106 : HasMH 18 106 := family (d:=15) (by decide)
#print axioms family
#print axioms order106

end HadamardMod18Johnson
