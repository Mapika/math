import Unsolved.Papers.HadamardModularExtension
import Unsolved.Papers.HadamardOddUnitPropagation

/-!
# Enlarging a modular Hadamard matrix while preserving a specified minor

A signed design inflates a square Hadamard submatrix. For an order-s minor
with Gram sI, the old order n must equal s times one minus the off-diagonal
product in the signed design. This includes Kuperberg's one-row construction.
-/
namespace HadamardMinorExtension
open HadamardModular
open scoped BigOperators

/-- Rows and columns specifying the minor may be chosen independently. -/
def Marked {s : ℕ} (m n : ℕ) (C : Matrix (Fin s) (Fin s) ℤ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) (ZMod m), IsMH H ∧
    ∃ row col : Fin s ↪ Fin n, ∀ i j, H (row i) (col j) = (C i j : ZMod m)

theorem Marked.hasMH {m n s : ℕ} {C : Matrix (Fin s) (Fin s) ℤ}
    (H : Marked m n C) : HasMH m n :=
  ⟨H.choose,H.choose_spec.1⟩

private noncomputable def splitIndex {n s : ℕ} (f : Fin s ↪ Fin n) :
    {i : Fin n // i ∉ Set.range f} ⊕ Fin s ≃ Fin n := by
  classical
  exact (Equiv.sumComm ..).trans ((Equiv.sumCongr (Equiv.ofInjective f f.injective)
    (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range f)))

@[simp] private theorem splitIndex_mark {n s : ℕ} (f : Fin s ↪ Fin n) (j : Fin s) :
    splitIndex f (.inr j) = f j := rfl

private def inflate {R K S V α : Type*} [Mul α]
    (A : Matrix (R ⊕ S) (K ⊕ S) α) (B : Matrix V V α) :
    Matrix (R ⊕ (S × V)) (K ⊕ (S × V)) α
  | .inl i, .inl j => A (.inl i) (.inl j)
  | .inr (i,_), .inl j => A (.inr i) (.inl j)
  | .inl i, .inr (j,_) => A (.inl i) (.inr j)
  | .inr (i,x), .inr (j,y) => A (.inr i) (.inr j) * B x y

private theorem separated_sum {S V α : Type*} [Fintype S] [Fintype V] [CommSemiring α]
    (f : S → α) (g : V → α) : (∑ z : S × V, f z.1 * g z.2) = (∑ j,f j)*(∑ y,g y) := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem inflated_orthogonal {m n s : ℕ} {R K V : Type*} [Fintype K] [Fintype V]
    (A : Matrix (R ⊕ Fin s) (K ⊕ Fin s) (ZMod m)) (B : Matrix V V (ZMod m))
    (old : ∀ i j, i ≠ j → ∑ k, A i k*A j k=0)
    (minor : ∀ i j : Fin s, ∑ k : Fin s, A (.inr i) (.inr k)*A (.inr j) (.inr k)=
      if i=j then (s:ZMod m) else 0)
    (width : Fintype.card K+s=n)
    (oldSign : ∀ i k, A i k=1 ∨ A i k= -1)
    (card : (Fintype.card V:ZMod m)=1) (row : ∀ x, ∑ y,B x y=1)
    (b : ZMod m) (dot : ∀ x y, x≠y → ∑ t,B x t*B y t=b)
    (balance : (n:ZMod m)=s*(1-b)) :
    ∀ i j, i≠j → ∑ t,inflate A B i t*inflate A B j t=0 := by
  classical
  let F := inflate A B
  have mixed (i : R) (a : Fin s) (x : V) :
      (∑ t,F (.inl i) t*F (.inr (a,x)) t) = 0 := by
    have h := old (.inl i) (.inr a) (by simp)
    rw [Fintype.sum_sum_type] at h ⊢
    change (∑ t : K,A (.inl i) (.inl t)*A (.inr a) (.inl t))+(∑ z : Fin s × V,A (.inl i) (.inr z.1)*(A (.inr a) (.inr z.1)*B x z.2))=_
    simp_rw [← mul_assoc]
    rwa [separated_sum (fun t => A (.inl i) (.inr t)*A (.inr a) (.inr t)) (B x),row,mul_one]
  rintro (i | ⟨a,x⟩) (j | ⟨c,y⟩) hij
  · have h := old (.inl i) (.inl j) (by simpa using hij)
    rw [Fintype.sum_sum_type] at h ⊢
    change (∑ t : K,A (.inl i) (.inl t)*A (.inl j) (.inl t))+(∑ z : Fin s × V,A (.inl i) (.inr z.1)*A (.inl j) (.inr z.1))=_
    simpa only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card,one_mul] using h
  · exact mixed i c y
  · simpa only [F,mul_comm] using mixed j a x
  · rw [Fintype.sum_sum_type]
    change (∑ t : K,A (.inr a) (.inl t)*A (.inr c) (.inl t))+
      (∑ z : Fin s × V,(A (.inr a) (.inr z.1)*B x z.2)*(A (.inr c) (.inr z.1)*B y z.2))=0
    simp_rw [mul_mul_mul_comm (A _ _) (B _ _) (A _ _) (B _ _)]
    rw [separated_sum (fun t => A (.inr a) (.inr t)*A (.inr c) (.inr t))
      (fun t => B x t*B y t), minor]
    split_ifs with hac
    · subst c
      have hxy : x≠y := fun e => hij (e ▸ rfl)
      rw [dot _ _ hxy]
      have square (t : K) : A (.inr a) (.inl t)*A (.inr a) (.inl t) = 1 := by
        rcases oldSign (.inr a) (.inl t) with h|h <;> simp [h]
      simp_rw [square]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
      have e := congrArg (fun d : ℕ => (d:ZMod m)) width
      push_cast at e
      linear_combination e + balance
    · have h := old (.inr a) (.inr c) (by simpa using hac)
      rw [Fintype.sum_sum_type,minor,if_neg hac] at h
      simpa using h

/-- A signed design with size and row sums one, and constant off-diagonal
inner product, expands a marked Hadamard minor while retaining it. -/
theorem design_step {m n s : ℕ} {C : Matrix (Fin s) (Fin s) ℤ}
    {V : Type*} [Fintype V] [Nonempty V] (B : Matrix V V (ZMod m))
    (b : ZMod m) (card : (Fintype.card V:ZMod m)=1)
    (sign : ∀ x y,B x y=1 ∨ B x y= -1) (row : ∀ x, ∑ y,B x y=1)
    (dot : ∀ x y,x≠y → ∑ t,B x t*B y t=b)
    (balance : (n:ZMod m)=s*(1-b))
    (hC : ∀ i j, ∑ t,C i t*C j t=if i=j then (s:ℤ) else 0)
    (H : Marked m n C) : Marked m (n+s*(Fintype.card V-1)) C := by
  classical
  obtain ⟨H,hH,ir,ic,hminor⟩ := H
  let R := {i : Fin n // i ∉ Set.range ir}
  let K := {i : Fin n // i ∉ Set.range ic}
  let er := splitIndex ir
  let ec := splitIndex ic
  let A : Matrix (R ⊕ Fin s) (K ⊕ Fin s) (ZMod m) := fun i j => H (er i) (ec j)
  have asign (i j) : A i j=1 ∨ A i j= -1 := hH.sign _ _
  have aold (i j) (h : i≠j) : ∑ t,A i t*A j t=0 :=
    (ec.sum_comp (fun z => H (er i) z*H (er j) z)).trans (hH.orthogonal _ _ (er.injective.ne h))
  have aeq (i j : Fin s) : A (.inr i) (.inr j)=(C i j:ZMod m) := hminor _ _
  have aminor (i j : Fin s) : ∑ t,A (.inr i) (.inr t)*A (.inr j) (.inr t)=
      if i=j then (s:ZMod m) else 0 := by
    have h := congrArg (fun z : ℤ => (z:ZMod m)) (hC i j)
    simpa only [aeq,Int.cast_sum,Int.cast_mul,Int.cast_ite,Int.cast_natCast,Int.cast_zero] using h
  have rwid : Fintype.card R+s=n := by simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr er
  have cwid : Fintype.card K+s=n := by simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr ec
  let F := inflate A B
  have orth := inflated_orthogonal A B aold aminor cwid asign card row b dot balance
  have fsign (i j) : F i j=1 ∨ F i j= -1 := by
    rcases i with i|⟨i,x⟩ <;> rcases j with j|⟨j,y⟩
    · exact asign _ _
    · exact asign _ _
    · exact asign _ _
    · rcases asign (.inr i) (.inr j) with h|h <;> rcases sign x y with g|g <;> simp [F,inflate,h,g]
  have size (J : Type) [Fintype J] (width : Fintype.card J+s=n) :
      Fintype.card (J ⊕ (Fin s × V))=n+s*(Fintype.card V-1) := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.mul_sub,Nat.mul_one]
    have pos := Fintype.card_pos (α:=V)
    have le : s≤s*Fintype.card V := Nat.le_mul_of_pos_right s pos
    omega
  let E := Fintype.equivFinOfCardEq (size R rwid)
  let G := Fintype.equivFinOfCardEq (size K cwid)
  let J : Matrix (Fin (n+s*(Fintype.card V-1))) _ (ZMod m) := fun i j => F (E.symm i) (G.symm j)
  have mark : ∃ x y, B x y=1 := by
    let x : V := Classical.choice ‹Nonempty V›
    by_contra! none
    have neg (y : V) : B x y= -1 := (sign x y).resolve_left (none x y)
    have z := row x
    simp only [neg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card,one_mul] at z
    exact none x x ((neg x).trans z)
  obtain ⟨x,y,hxy⟩ := mark
  let redRow : Fin s ↪ Fin (n+s*(Fintype.card V-1)) :=
    ⟨fun i => E (.inr (i,x)),fun _ _ h => congrArg Prod.fst (Sum.inr.inj (E.injective h))⟩
  let redCol : Fin s ↪ Fin (n+s*(Fintype.card V-1)) :=
    ⟨fun j => G (.inr (j,y)),fun _ _ h => congrArg Prod.fst (Sum.inr.inj (G.injective h))⟩
  refine ⟨J,⟨fun i j => fsign _ _,fun i j hij => ?_⟩,redRow,redCol,fun i j => ?_⟩
  · exact (G.symm.sum_comp (fun z => F (E.symm i) z*F (E.symm j) z)).trans
      (orth _ _ (E.symm.injective.ne hij))
  · change F (E.symm (E (.inr (i,x)))) (G.symm (G (.inr (j,y)))) = _
    rw [E.symm_apply_apply,G.symm_apply_apply]
    change A (.inr i) (.inr j)*B x y=_
    rw [hxy,mul_one,aeq]

open HadamardCharacterBlock in
/-- Paley character tables supply the design for each pair of primes with
the required order and residue. The integer Hadamard minor is retained. -/
theorem prime_step {m n s p q : ℕ} {C : Matrix (Fin s) (Fin s) ℤ}
    [Fact p.Prime] [Fact q.Prime] (hp : p%4=3) (hq : q%4=3)
    (hv : p*q≡1 [MOD m]) (hn : n≡s*(1+q) [MOD m])
    (hC : ∀ i j, ∑ t,C i t*C j t=if i=j then (s:ℤ) else 0)
    (H : Marked m n C) : Marked m (n+s*(p*q-1)) C := by
  classical
  have cp := character_spec (ZMod p) (ZMod m) (by rw [ZMod.ringChar_zmod_n]; omega) (by simpa using hp)
  have cq := character_spec (ZMod q) (ZMod m) (by rw [ZMod.ringChar_zmod_n]; omega) (by simpa using hq)
  have reg := regular_spec cq
  have product := (ZMod.natCast_eq_natCast_iff ..).mpr hv
  have hc : (Fintype.card (ZMod p):ZMod m)*Fintype.card (ZMod q)=1 := by simpa using product
  have bal : (n:ZMod m)=(s:ZMod m)*(1- -(Fintype.card (ZMod q):ZMod m)) := by
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr hn
  simpa only [Fintype.card_prod,ZMod.card] using
    design_step _ _ (by simpa only [Fintype.card_prod,Nat.cast_mul] using hc)
      (block_sign cp reg) (block_row cp reg) (block_pairs cp reg hc) bal hC H

#print axioms design_step
#print axioms prime_step
end HadamardMinorExtension
