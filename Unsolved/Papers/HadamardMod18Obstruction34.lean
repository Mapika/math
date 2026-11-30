import Unsolved.Papers.HadamardMod18Block34
import Unsolved.Papers.HadamardMod18Transpose34

/-!
STATUS: PARTIAL

At order 34 the rows with a fixed parity of Hamming weight can be
oriented to have all their pairwise dot products equal to 18. Applying
this to both axes supplies the integral block obstruction, and hence the
remaining exception in the full spectrum at modulus eighteen.
-/

namespace HadamardMod18Obstruction34

open scoped BigOperators

abbrev I := Fin 34
private abbrev Mat := Matrix I I ℤ

private def dot (A : Mat) (i j : I) : ℤ := ∑ t, A i t * A j t

private def bit (a : ℤ) : ℤ := if a = -1 then 1 else 0
private def wt (A : Mat) (i : I) : ℤ := ∑ t, bit (A i t)
private def group (A : Mat) (i : I) : Bool := decide (wt A i % 2 = 0)

private lemma dot_self {A : Mat} (h : ∀ i j, A i j = 1 ∨ A i j = -1)
    (i : I) : dot A i i = 34 := by
  have hh (t : I) : A i t * A i t = 1 := by rcases h i t with q|q <;> rw [q] <;> norm_num
  simp [dot,hh,I]

private lemma dot_cases {A : Mat} (h : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hg : ∀ i j, i ≠ j → 9 ∣ dot A i j) (i j : I) (hne : i ≠ j) :
    (group A i = group A j → dot A i j = 18 ∨ dot A i j = -18) ∧
    (group A i ≠ group A j → dot A i j = 0) := by
  have per (t : I) : A i t*A j t = 1-2*bit (A i t)-2*bit (A j t)+4*(bit (A i t)*bit (A j t)) := by
    rcases h i t with a|a <;> rcases h j t with b|b <;> rw [a,b] <;> norm_num [bit]
  have eq : dot A i j = 34-2*wt A i-2*wt A j+4*(∑ t,bit (A i t)*bit (A j t)) := by
    unfold dot wt
    simp only [per, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    norm_num [I]
  have sides (t : I) : -1 ≤ A i t*A j t ∧ A i t*A j t ≤ 1 := by
    rcases h i t with a|a <;> rcases h j t with b|b <;> rw [a,b] <;> norm_num
  have lo : -34 ≤ dot A i j := by
    simpa [dot,I] using (Finset.sum_le_sum fun (t : I) (_ : t ∈ Finset.univ) => (sides t).1)
  have hi : dot A i j ≤ 34 := by
    simpa [dot,I] using (Finset.sum_le_sum fun (t : I) (_ : t ∈ Finset.univ) => (sides t).2)
  have div := hg i j hne
  by_cases a : wt A i % 2 = 0 <;> by_cases b : wt A j % 2 = 0 <;>
    simp [group,a,b] <;> omega

private def signedRows (A : Mat) (e : I → ℤ) : Mat := fun i j => e i*A i j

private lemma dot_signed (A : Mat) (e : I → ℤ) (i j : I) :
    dot (signedRows A e) i j = e i*e j*dot A i j := by
  simp only [dot,signedRows,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma signed_entries {A : Mat} (h : ∀ i j, A i j = 1 ∨ A i j = -1)
    {e : I → ℤ} (he : ∀ i, e i=1 ∨ e i= -1) :
    ∀ i j, signedRows A e i j=1 ∨ signedRows A e i j= -1 := by
  intro i j
  rcases he i with a|a <;> rcases h i j with b|b <;> norm_num [signedRows,a,b]

private lemma triangle {A : Mat} (h : ∀ i j, A i j = 1 ∨ A i j = -1) (k i j : I) :
    dot A k i + dot A k j - dot A i j ≤ 34 := by
  have per (t : I) : A k t*A i t+A k t*A j t-A i t*A j t ≤ 1 := by
    rcases h k t with a|a <;> rcases h i t with b|b <;> rcases h j t with c|c <;>
      rw [a,b,c] <;> norm_num
  simpa [dot,Finset.sum_add_distrib,Finset.sum_sub_distrib,I] using
    (Finset.sum_le_sum fun (t : I) (_ : t ∈ Finset.univ) => per t)

private theorem orient {A : Mat} (h : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hg : ∀ i j, i ≠ j → 9 ∣ dot A i j) :
    ∃ (e : I → ℤ) (g : I → Bool), (∀ i, e i=1 ∨ e i= -1) ∧
      ∀ i j, dot (signedRows A e) i j =
        (if i=j then 16 else 0) + (if g i=g j then 18 else 0) := by
  classical
  let g := group A
  let anchor (b : Bool) : I := if hb : ∃ i, g i=b then hb.choose else 0
  have anc (i : I) : g (anchor (g i)) = g i := by
    have hh : ∃ j, g j=g i := ⟨i,rfl⟩
    simpa only [anchor,dif_pos hh] using hh.choose_spec
  let e (i : I) : ℤ := if dot A (anchor (g i)) i < 0 then -1 else 1
  have he (i : I) : e i=1 ∨ e i= -1 := by dsimp [e]; split_ifs <;> simp
  have ea (i : I) : e (anchor (g i)) = 1 := by
    dsimp only [e]
    rw [anc i,dot_self h]
    decide
  have pos (i : I) : 18 ≤ dot (signedRows A e) (anchor (g i)) i := by
    rw [dot_signed,ea,one_mul]
    by_cases hh : anchor (g i)=i
    · have d : dot A (anchor (g i)) i=34 := by rw [hh,dot_self h]
      simp [e,d]
    · rcases (dot_cases h hg _ _ hh).1 (anc i) with q|q <;> norm_num [e,q]
  refine ⟨e,g,he,fun i j => ?_⟩
  by_cases ij : i=j
  · subst j
    simp [dot_self (signed_entries h he)]
  by_cases gc : g i=g j
  · have p := pos i
    have q := pos j
    rw [← gc] at q
    have tr := triangle (signed_entries h he) (anchor (g i)) i j
    have low : 0 < dot (signedRows A e) i j := by omega
    simp only [if_neg ij,if_pos gc,zero_add]
    rw [dot_signed] at low ⊢
    have val : e i*e j*dot A i j = 18 ∨ e i*e j*dot A i j = -18 := by
      rcases (dot_cases h hg i j ij).1 gc with d|d <;>
        rcases he i with a|a <;> rcases he j with b|b <;> norm_num [a,b,d]
    omega
  · have z := (dot_cases h hg i j ij).2 gc
    simp [dot_signed,ij,gc,z]

private lemma dot_fixed {A : Mat} {e : I → ℤ} (he : ∀ i, e i=1 ∨ e i= -1) (i j : I) :
    dot (signedRows A e).transpose i j = dot A.transpose i j := by
  apply Finset.sum_congr rfl
  intro t _
  rcases he t with h|h <;> simp [signedRows,h]

/-- Simultaneously orient rows and columns of an integer sign matrix.
The Gram conditions are supplied modulo nine, and the conclusion holds over ℤ. -/
theorem oriented_grams {A : Matrix I I ℤ} (h : ∀ i j, A i j=1 ∨ A i j= -1)
    (hr : ∀ i j, i ≠ j → 9 ∣ (A*A.transpose) i j)
    (hc : ∀ i j, i ≠ j → 9 ∣ (A.transpose*A) i j) :
    ∃ (H : Matrix I I ℤ) (row col : I → Bool),
      (∀ i j, (H*H.transpose) i j =
        (if i=j then 16 else 0) + (if row i=row j then 18 else 0)) ∧
      (∀ i j, (H.transpose*H) i j =
        (if i=j then 16 else 0) + (if col i=col j then 18 else 0)) := by
  obtain ⟨e,row,he,hr'⟩ := orient h hr
  let B := signedRows A e
  have hb : ∀ i j, B.transpose i j=1 ∨ B.transpose i j= -1 :=
    fun i j => signed_entries h he j i
  have hcb (i j : I) (ij : i ≠ j) : 9 ∣ dot B.transpose i j := by
    rw [dot_fixed he]
    exact hc i j ij
  obtain ⟨f,col,hf,hc'⟩ := orient hb hcb
  refine ⟨(signedRows B.transpose f).transpose,row,col,?_,?_⟩
  · intro i j
    change dot (signedRows B.transpose f).transpose i j = _
    rw [dot_fixed hf,Matrix.transpose_transpose]
    exact hr' i j
  · intro i j
    rw [Matrix.transpose_transpose]
    exact hc' i j

/-- There is no sign matrix of order 34 whose distinct row products
vanish modulo nine. -/
theorem not_order34_mod9 : ¬ HadamardModular.HasMH 9 34 := by
  intro h
  obtain ⟨H,hs,hr⟩ := (HadamardModular.hasMH_iff_integer 9 34).mp h
  have hc := HadamardMod18Transpose34.transpose_gram H hr
  obtain ⟨K,row,col,r,c⟩ := oriented_grams hs
    (fun i j ij => Int.modEq_zero_iff_dvd.mp (by simpa [ij] using hr i j))
    (fun i j ij => Int.modEq_zero_iff_dvd.mp (by simpa [ij] using hc i j))
  exact HadamardMod18Block34.no_matrix K row col r c

/-- Nonexistence at modulus eighteen follows by reducing modulo nine. -/
theorem not_order34 : ¬ HadamardModular.HasMH 18 34 := by
  intro h
  obtain ⟨H,hs,hg⟩ := (HadamardModular.hasMH_iff_integer 18 34).mp h
  apply not_order34_mod9
  exact (HadamardModular.hasMH_iff_integer 9 34).mpr
    ⟨H,hs,fun i j => (hg i j).of_dvd (by decide)⟩

#print axioms oriented_grams
#print axioms not_order34_mod9
#print axioms not_order34

end HadamardMod18Obstruction34
