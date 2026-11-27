import Unsolved.Papers.HadamardMinorExtension

/-!
# An additive modular Hadamard construction from a weighing minor

Inside a marked sign minor, replace each supported cell of the weighing matrix by
its sign times `2I-J` and each zero cell by its marked sign times `J`. The new
size of each cell is one modulo the modulus. Off-phase row products are corrected
by minus four times the weighing Gram, and an aligned copy of the minor survives.
-/

namespace HadamardWeighingMinor

open HadamardModular HadamardMinorExtension
open scoped BigOperators

private noncomputable def splitIndex {n s : ℕ} (f : Fin s ↪ Fin n) :
    {i : Fin n // i ∉ Set.range f} ⊕ Fin s ≃ Fin n := by
  classical
  exact (Equiv.sumComm ..).trans ((Equiv.sumCongr (Equiv.ofInjective f f.injective)
    (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range f)))

private def cell {m v : ℕ} (a w : ZMod m) (i j : Fin v) : ZMod m :=
  (a - 2*w) + (if j=i then 2*w else 0)

private theorem cell_dot {m v : ℕ} (hv : (v : ZMod m)=1)
    (a b w z : ZMod m) (i j : Fin v) :
    ∑ t, cell a w i t * cell b z j t = a*b - (if i=j then 0 else 4*w*z) := by
  classical
  simp only [cell,add_mul,mul_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,hv,one_mul]
  simp_rw [mul_ite,ite_mul,mul_zero,zero_mul]
  simp only [ite_self,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  by_cases h : i=j <;> simp [h,Ne.symm] <;> ring

private def parent {R S V : Type*} : R ⊕ S × V → R ⊕ S
  | .inl i => .inl i
  | .inr (i,_) => .inr i

private def phase {R S V : Type*} (v₀ : V) : R ⊕ S × V → V
  | .inl _ => v₀
  | .inr (_,x) => x

private def weight {R S : Type*} {m : ℕ} (W : S → S → ℤ) : R ⊕ S → S → ZMod m
  | .inl _, _ => 0
  | .inr i, j => W i j

/-- Expand all entries in the support of a weighing matrix and preserve its
sign completion. The mark need only agree with the weighing matrix on its support. -/
theorem step {m n s l : ℕ} {W C : Matrix (Fin s) (Fin s) ℤ}
    (support : ∀ i j, W i j ≠ 0 → W i j = C i j)
    (gram : ∀ i j, ∑ k,W i k * W j k = if i=j then (l:ℤ) else 0)
    (hn : (n:ZMod m)=4*l)
    (hC : Marked m n C) : Marked m (n+s*m) C := by
  classical
  obtain ⟨H,hH,ir,ic,hminor⟩ := hC
  let R := {i : Fin n // i ∉ Set.range ir}
  let K := {i : Fin n // i ∉ Set.range ic}
  let er := splitIndex ir
  let ec := splitIndex ic
  let A : Matrix (R ⊕ Fin s) (K ⊕ Fin s) (ZMod m) := fun i j => H (er i) (ec j)
  have asign (i j) : A i j=1 ∨ A i j= -1 := hH.sign _ _
  have aeq (i j : Fin s) : A (.inr i) (.inr j)=(C i j:ZMod m) := hminor _ _
  have agram (i j) : ∑ t,A i t*A j t=if i=j then (n:ZMod m) else 0 := by
    rw [show (∑ t,A i t*A j t)=∑ z,H (er i) z * H (er j) z from
      ec.sum_comp (fun z => H (er i) z * H (er j) z)]
    split_ifs with h
    · subst j
      have f (z) : H (er i) z*H (er i) z=1 := by
        rcases hH.sign (er i) z with h|h <;> simp [h]
      simp [f]
    · exact hH.orthogonal _ _ (er.injective.ne h)
  let T := R ⊕ Fin s × (Fin (m+1))
  let v₀ : (Fin (m+1)) := 0
  let F : Matrix T (K ⊕ Fin s × (Fin (m+1))) (ZMod m) := fun i j =>
    match j with
    | .inl t => A (parent i) (.inl t)
    | .inr (k,y) => cell (A (parent i) (.inr k)) (weight W (parent i) k) (phase v₀ i) y
  have hv : ((m+1:ℕ):ZMod m)=1 := by simp
  have fsign (i j) : F i j=1 ∨ F i j= -1 := by
    rcases j with t|⟨k,y⟩
    · exact asign _ _
    rcases i with i|⟨i,x⟩
    · simpa [F,parent,weight,cell] using asign (.inl i) (.inr k)
    · by_cases h : W i k = 0
      · simpa [F,parent,weight,cell,h] using asign (.inr i) (.inr k)
      · have e : (W i k:ZMod m) = A (.inr i) (.inr k) := (congrArg (fun z:ℤ => (z:ZMod m)) (support _ _ h)).trans (aeq _ _).symm
        change cell (A (.inr i) (.inr k)) (W i k:ZMod m) x y=1 ∨
          cell (A (.inr i) (.inr k)) (W i k:ZMod m) x y= -1
        rw [e]; rcases asign (.inr i) (.inr k) with h|h <;> rw [h] <;>
          by_cases eq : y=x <;> norm_num [cell,eq]
  have fdot (i j : T) : ∑ t,F i t*F j t =
      (if parent i=parent j then (n:ZMod m) else 0) -
      (if phase v₀ i=phase v₀ j then 0 else
        4*∑ k,weight W (parent i) k * weight W (parent j) k) := by
    rw [Fintype.sum_sum_type]
    change (∑ t : K,A (parent i) (.inl t)*A (parent j) (.inl t))+
      (∑ z : Fin s × (Fin (m+1)),cell (A (parent i) (.inr z.1)) (weight W (parent i) z.1) (phase v₀ i) z.2 *
        cell (A (parent j) (.inr z.1)) (weight W (parent j) z.1) (phase v₀ j) z.2) = _
    rw [Fintype.sum_prod_type]
    simp_rw [cell_dot hv]
    have old := agram (parent i) (parent j)
    rw [Fintype.sum_sum_type] at old
    rw [← old]
    split_ifs <;> simp [Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc,add_sub_assoc]
  have orth (i j : T) (ne : i≠j) : ∑ t,F i t*F j t=0 := by
    rw [fdot]
    rcases i with i|⟨i,x⟩ <;> rcases j with j|⟨j,y⟩
    · have h : i≠j := fun e => ne (e ▸ rfl)
      simp [parent,phase,h]
    · simp [parent,weight]
    · simp [parent,weight]
    · have h := congrArg (fun z:ℤ => (z:ZMod m)) (gram i j)
      push_cast at h
      by_cases he : i=j
      · subst j
        have hx : x≠y := fun e => ne (e ▸ rfl)
        simp [phase,parent,weight,hx,hn] at h ⊢
        rw [h]; ring
      · simp [parent,weight,phase,he] at h ⊢
        simp [h]
  have size (I : Type) [Fintype I] (width : Fintype.card I+s=n) :
      Fintype.card (I ⊕ Fin s × (Fin (m+1)))=n+s*m := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.mul_add,Nat.mul_one]
    omega
  let E := Fintype.equivFinOfCardEq (size R (by simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr er))
  let G := Fintype.equivFinOfCardEq (size K (by simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr ec))
  let J : Matrix (Fin (n+s*m)) (Fin (n+s*m)) (ZMod m) := fun i j => F (E.symm i) (G.symm j)
  let r : Fin s ↪ Fin (n+s*m) :=
    ⟨fun i => E (.inr (i,v₀)),fun _ _ h => congrArg Prod.fst (Sum.inr.inj (E.injective h))⟩
  let c : Fin s ↪ Fin (n+s*m) :=
    ⟨fun j => G (.inr (j,v₀)),fun _ _ h => congrArg Prod.fst (Sum.inr.inj (G.injective h))⟩
  refine ⟨J,⟨fun i j => fsign _ _,fun i j hij => ?_⟩,r,c,fun i j => ?_⟩
  · exact (G.symm.sum_comp (fun z => F (E.symm i) z*F (E.symm j) z)).trans
      (orth _ _ (E.symm.injective.ne hij))
  · change F (E.symm (E (.inr (i,v₀)))) (G.symm (G (.inr (j,v₀)))) = _
    simpa [F,parent,phase,cell] using aeq i j

private theorem exists_symmetric (l : ℕ) : ∃ W : Matrix (Fin (2^l)) (Fin (2^l)) ℤ,
    (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧ (∀ i j, W i j = W j i) ∧
    ∀ i j, ∑ k,W i k * W j k = if i=j then (l:ℤ) else 0 := by
  classical
  induction l with
  | zero => exact ⟨0,by simp,by simp,by simp⟩
  | succ l ih =>
    obtain ⟨W,sign,symm,gram⟩ := ih
    let delta (i j : (Fin (2^l))) : ℤ := if j=i then 1 else 0
    let B : Matrix ((Fin (2^l)) ⊕ (Fin (2^l))) ((Fin (2^l)) ⊕ (Fin (2^l))) ℤ := fun i j => match i,j with
      | .inl a,.inl b => W a b
      | .inr a,.inr b => -W a b
      | .inl a,.inr b | .inr a,.inl b => delta a b
    have delta_dot (i j : (Fin (2^l))) : ∑ k,delta i k * delta j k = if i=j then 1 else 0 := by
      simp [delta,eq_comm]
    have Bsign (i j) : B i j=0 ∨ B i j=1 ∨ B i j= -1 := by
      rcases i with i|i <;> rcases j with j|j
      · exact sign _ _
      · by_cases h : j=i <;> simp [B,delta,h]
      · by_cases h : j=i <;> simp [B,delta,h]
      · rcases sign i j with h|h|h <;> simp [B,h]
    have Bsymm (i j) : B i j=B j i := by
      rcases i with i|i <;> rcases j with j|j <;> simp [B,delta,symm i j,eq_comm]
    have Bgram (i j) : ∑ k,B i k * B j k = if i=j then ((l+1:ℕ):ℤ) else 0 := by
      rw [Fintype.sum_sum_type]
      rcases i with i|i <;> rcases j with j|j
      · simp only [B,delta_dot,gram,Sum.inl.injEq,Nat.cast_add,Nat.cast_one]
        split_ifs <;> ring
      · simp [B,delta,ite_mul,mul_ite,Finset.sum_ite_eq',symm i j]
      · simp [B,delta,ite_mul,mul_ite,Finset.sum_ite_eq',symm i j]
      · simp only [B,neg_mul_neg,delta_dot,gram,Sum.inr.injEq,Nat.cast_add,Nat.cast_one]
        split_ifs <;> ring
    let e := Fintype.equivFinOfCardEq (α:=(Fin (2^l)) ⊕ (Fin (2^l))) (show Fintype.card ((Fin (2^l)) ⊕ (Fin (2^l)))=2^(l+1) by
      simp [pow_succ,Nat.mul_two])
    refine ⟨fun i j => B (e.symm i) (e.symm j),fun i j => Bsign _ _,fun i j => Bsymm _ _,?_⟩
    intro i j
    simpa only [Equiv.apply_eq_iff_eq] using
      (e.symm.sum_comp (fun k => B (e.symm i) k * B (e.symm j) k)).trans (Bgram _ _)

/-- Every weight admits a sign completion on a binary-power index set. -/
theorem exists_template (l : ℕ) : ∃ W C : Matrix (Fin (2^l)) (Fin (2^l)) ℤ,
    (∀ i j, C i j=1 ∨ C i j= -1) ∧
    (∀ i j, W i j≠0 → W i j=C i j) ∧
    (∀ i j, ∑ k,W i k*W j k=if i=j then (l:ℤ) else 0) := by
  obtain ⟨W,sign,_,gram⟩ := exists_symmetric l
  let C : Matrix (Fin (2^l)) (Fin (2^l)) ℤ := fun i j => if W i j=0 then 1 else W i j
  refine ⟨W,C,?_,?_,gram⟩
  · intro i j
    rcases sign i j with h|h|h <;> simp [C,h]
  · intro i j h
    simp [C,h]

#print axioms exists_template
#print axioms step
end HadamardWeighingMinor
