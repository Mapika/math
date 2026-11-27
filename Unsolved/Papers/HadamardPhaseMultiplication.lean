import Unsolved.Papers.HadamardTwoBlockProjective

/-!
# Multiplication of an even modular Hadamard order by an incidence array

Replace a phase of 1 by the seed and a phase of i by its signed
row-pair rotation. Equal incidence row sizes cancel the mixed inner
products. The identity incidence matrix gives the multiplier m+2 at every
odd modulus m. Projective point-hyperplane incidence gives a second family.
-/

namespace HadamardPhaseMultiplication
open HadamardModular HadamardProjectiveDesign
open scoped BigOperators HadamardProjectiveDesign

private theorem row_pair {m n h : ℕ} (H : HasMH m n) (size : Fintype.card (Bool × Fin h)=n) :
    let R := Bool × Fin h
    ∃ P Q : R → R → ZMod m, SignMatrix P ∧ SignMatrix Q ∧
      (∀ r s : R, (∑ t,P r t*P s t)=if r=s then (n:ZMod m) else 0) ∧
      (∀ r s : R, (∑ t,Q r t*Q s t)=∑ t,P r t*P s t) ∧
      (∀ r s : R, (∑ t,Q r t*P s t)= -∑ t,P r t*Q s t) := by
  classical
  obtain ⟨A,good⟩ := H
  let R := Bool × Fin h
  let e : R ≃ Fin n := Fintype.equivFinOfCardEq size
  let P (r t : R) := A (e r) (e t)
  let Q (r t : R) := if r.1 then -P (false,r.2) t else P (true,r.2) t
  let inner (f g : R → ZMod m) := ∑ t,f t*g t
  have pp (r s : R) : inner (P r) (P s) = if r=s then (n : ZMod m) else 0 := by
    change (∑ t,A (e r) (e t)*A (e s) (e t))=_
    rw [e.sum_comp (fun t => A (e r) t*A (e s) t),good.gram]; simp
  have psum (r s : R) : (∑ t,P r t*P s t)=if r=s then (n : ZMod m) else 0 := pp r s
  have qq (r s : R) : inner (Q r) (Q s) = inner (P r) (P s) := by
    rcases r with ⟨a,i⟩; rcases s with ⟨b,j⟩
    cases a <;> cases b <;> simp [inner,Q,psum] <;> simp_all [R,Prod.mk.injEq]
  have qp (r s : R) : inner (Q r) (P s) = -inner (P r) (Q s) := by
    rcases r with ⟨a,i⟩; rcases s with ⟨b,j⟩
    cases a <;> cases b <;> simp [inner,Q,psum] <;> simp_all [R,Prod.mk.injEq]
  have sigQ (r t : R) : Q r t=1 ∨ Q r t= -1 := by
    cases hr : r.1
    · simpa [Q,hr,P] using good.sign (e (true,r.2)) (e t)
    · rcases good.sign (e (false,r.2)) (e t) with v|v <;> simp [Q,hr,P,v]
  exact ⟨P,Q,fun r t => good.sign (e r) (e t),sigQ,pp,qq,qp⟩

/-- The full fourth-root substitution. A pair of signed arrays encodes
four phases, and the paired rows realize each as a signed permutation of
the seed. The operation preserves the seed's power of two when the
number of array rows is odd. -/
theorem pair_multiplier {m n : ℕ} (hm : Odd m) (hn : Even n) (H : HasMH m n)
    {ι : Type*} [Fintype ι] (pair : HadamardTwoBlockProjective.PhasePair m ι) :
    HasMH m (Fintype.card ι*n) := by
  classical
  obtain ⟨h,eh⟩ := hn
  let R := Bool × Fin h
  have size : Fintype.card R=n := by simp [R,eh,two_mul]
  obtain ⟨P,Q,sp,sq,pp,qq,qp⟩ := row_pair H size
  obtain ⟨A,B,sa,sb,cross,sumDot⟩ := pair
  have two := (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm)
  let u : ZMod m := ↑two.unit⁻¹
  have hw : (two.unit:ZMod m)=2 := two.unit_spec
  have inv : u*2=1 := hw ▸ two.unit.inv_mul
  let X (i j : ι) := u*(A i j+B i j)
  let Y (i j : ι) := u*(A i j-B i j)
  let Z : Matrix (ι × R) (ι × R) (ZMod m) := fun i j =>
    X i.1 j.1*P i.2 j.2+Y i.1 j.1*Q i.2 j.2
  have G : IsMH Z := by
    constructor
    · rintro ⟨i,r⟩ ⟨j,t⟩
      change X i j*P r t+Y i j*Q r t=1 ∨ X i j*P r t+Y i j*Q r t= -1
      rcases sa i j with a|a <;> rcases sb i j with b|b
      · simpa [X,Y,a,b,← two_mul,inv] using sp r t
      · simpa [X,Y,a,b,← two_mul,inv] using sq r t
      · rcases sq r t with z|z <;> simp [X,Y,a,b,z] <;> first | left; linear_combination inv | right; linear_combination -inv
      · rcases sp r t with z|z <;> simp [X,Y,a,b,z] <;> first | left; linear_combination inv | right; linear_combination -inv
    · rintro ⟨i,r⟩ ⟨j,s⟩ ne
      rw [Fintype.sum_prod_type]
      let a := ∑ t,P r t*P s t
      let b := ∑ t,P r t*Q s t
      have block (j' : ι) : (∑ t,Z (i,r) (j',t)*Z (j,s) (j',t)) =
          (2*u^2)*((A i j'*A j j'+B i j'*B j j')*a+(B i j'*A j j'-A i j'*B j j')*b) := by
        have term (t : R) : Z (i,r) (j',t)*Z (j,s) (j',t) =
            (X i j'*X j j')*(P r t*P s t)+(X i j'*Y j j')*(P r t*Q s t)+
            (Y i j'*X j j')*(Q r t*P s t)+(Y i j'*Y j j')*(Q r t*Q s t) := by
          dsimp only [Z]; ring
        have qr : (∑ t : R,Q r t*Q s t)=a := qq r s
        have mix : (∑ t : R,Q r t*P s t)= -b := qp r s
        simp only [term,Finset.sum_add_distrib,← Finset.mul_sum,qr,mix]
        dsimp only [a,b,X,Y]; ring
      simp only [block,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,
        cross,sub_self,zero_mul,add_zero]
      by_cases ij : i=j
      · subst j
        have rs : r≠s := fun eq => ne (Prod.ext rfl eq)
        simp [a,pp,rs]
      · rw [sumDot i j ij,zero_mul,mul_zero]
  simpa only [Fintype.card_prod,size] using hasMH_of_fintype G

/-- Binary incidence rows of weight k and intersection l supply an order
multiplier when their length is twice k-l in the coefficient ring. -/
theorem incidence_multiplier {m n : ℕ} (hn : Even n) (H : HasMH m n)
    {ι : Type*} [Fintype ι] (D : Matrix ι ι (ZMod m)) (k l : ZMod m)
    (binary : ∀ i j, D i j=0 ∨ D i j=1)
    (row : ∀ i, ∑ t,D i t=k) (dot : ∀ i j,i≠j → ∑ t,D i t*D j t=l)
    (balance : (Fintype.card ι : ZMod m)=2*(k-l)) :
    HasMH m (Fintype.card ι*n) := by
  classical
  obtain ⟨h,eh⟩ := hn
  let R := Bool × Fin h
  have size : Fintype.card R=n := by simp [R,eh,two_mul]
  let inner (f g : R → ZMod m) := ∑ t,f t*g t
  obtain ⟨P,Q,sigP,sigQ,pp,qq,qp⟩ := row_pair H size
  change ∀ r s,inner (Q r) (Q s)=inner (P r) (P s) at qq
  change ∀ r s,inner (Q r) (P s)= -inner (P r) (Q s) at qp
  change ∀ r s,inner (P r) (P s)=_ at pp
  let Z : Matrix (ι × R) (ι × R) (ZMod m) := fun u v =>
    (1-D u.1 v.1)*P u.2 v.2 + D u.1 v.1*Q u.2 v.2
  have G : IsMH Z := by
    constructor
    · rintro ⟨i,r⟩ ⟨j,t⟩
      rcases binary i j with d|d
      · simpa [Z,d] using sigP r t
      · simpa [Z,d] using sigQ r t
    · rintro ⟨i,r⟩ ⟨j,s⟩ ne
      rw [Fintype.sum_prod_type]
      let a := inner (P r) (P s)
      let b := inner (P r) (Q s)
      have block (t : ι) : (∑ v,Z (i,r) (t,v)*Z (j,s) (t,v)) =
          a+(-a-b)*D i t+(-a+b)*D j t+(2*a)*(D i t*D j t) := by
        rcases binary i t with di|di <;> rcases binary j t with dj|dj <;>
          simp only [Z,di,dj,sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_add,mul_zero,
            mul_one] <;>
          change inner _ _ = _ <;> dsimp only [a,b] <;> first | rfl | (rw [qq]; ring) | (rw [qp]; ring) | ring
      by_cases ij : i=j
      · subst j
        have rs : r≠s := fun eq => ne (Prod.ext rfl eq)
        have az : a=0 := by simp [a,pp,rs]
        simp only [block,az,neg_zero,zero_sub,zero_add,mul_zero,zero_mul,add_zero]
        exact Finset.sum_eq_zero (fun t _ => by ring)
      · simp only [block,Finset.sum_add_distrib,← Finset.mul_sum,row,dot i j ij,
          Finset.sum_const,Finset.card_univ,nsmul_eq_mul,balance]
        ring
  simpa only [Fintype.card_prod,size] using hasMH_of_fintype G

/-- An explicit odd multiplier representing two at every odd modulus. -/
theorem identity_multiplier {m n : ℕ} (hn : Even n) (H : HasMH m n) :
    HasMH m ((m+2)*n) := by
  let D : Matrix (Fin (m+2)) (Fin (m+2)) (ZMod m) := 1
  have q := incidence_multiplier hn H D 1 0
    (fun i j => by by_cases eq : i=j <;> simp [D,eq])
    (fun i => by simp [D,Matrix.one_apply])
    (fun i j ne => by simp [D,Matrix.one_apply,ne])
    (by simp)
  simpa using q

/-- A geometric-sum identity in the residue ring produces an odd
multiplier that works simultaneously for every even seed order. -/
theorem projective {m : ℕ} (hm : Odd m) (c : ZMod m) (hc : IsUnit c) (D : ℕ)
    (oddD : Odd D) (balance : (∑ i ∈ Finset.range (D+2),c^i)=2*c^D) :
    ∃ v : ℕ, Odd v ∧ (v:ZMod m)=2*c^D ∧
      ∀ n : ℕ, Even n → HasMH m n → HasMH m (v*n) := by
  classical
  obtain ⟨t,_,pt,t4,tc⟩ := HadamardOddUnitPropagation.prime_mod_four hm hc.unit
    (by decide : Nat.Coprime 1 4) 2
  let : Fact t.Prime := ⟨pt⟩
  have tv : (t:ZMod m)=c := tc.trans hc.unit_spec
  let F := ZMod t
  let I := Points F (D+1)
  let A := incidence F (D+1) (ZMod m)
  have card : Fintype.card I=pointsOfRank t (D+2) := by simp [I,F,point_count]
  have sizes (b : ℕ) : (pointsOfRank t b:ZMod m)=∑ i ∈ Finset.range b,c^i := by
    simp [pointsOfRank,tv]
  obtain ⟨binary,row,_,dot⟩ := incidence_counts (F:=F) (d:=D+1) (ZMod m)
  have divs : (pointsOfRank t (D+1):ZMod m)-(pointsOfRank t D:ZMod m)=c^D := by
    rw [sizes,sizes,Finset.sum_range_succ]; ring
  have vb : (Fintype.card I:ZMod m)=2*c^D := by rw [card,sizes,balance]
  have parity := HadamardPrimitiveProjectiveSeed.size_mod_two (t:=t) (by change t%4=1 at t4; omega) (D+2)
  change (pointsOfRank t (D+2))%2=(D+2)%2 at parity
  refine ⟨_,Nat.odd_iff.mpr (by rw [card]; have := Nat.odd_iff.mp oddD; omega),vb,?_⟩
  exact fun n hn H => incidence_multiplier hn H A _ _ binary
    (by simpa only [F,ZMod.card] using row)
    (by simpa only [F,ZMod.card,Nat.add_sub_cancel] using dot) (divs.symm ▸ vb)

#print axioms pair_multiplier
#print axioms projective
#print axioms incidence_multiplier
#print axioms identity_multiplier
end HadamardPhaseMultiplication
