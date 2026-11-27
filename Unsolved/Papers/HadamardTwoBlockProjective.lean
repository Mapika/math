import Unsolved.Papers.HadamardProjectiveDesign
import Unsolved.Papers.HadamardOddUnitPropagation
import Unsolved.Papers.HadamardPrimitiveProjectiveSeed

/-!
# A projective incidence matrix in a two-block sign array

The constant sign matrix, with an optional negative diagonal, commutes
with the regular symmetric incidence array. The projective parameters
prescribe the precise congruence required for the doubled Gram matrix.
-/
namespace HadamardTwoBlockProjective
open HadamardProjectiveDesign HadamardModular
open scoped BigOperators HadamardProjectiveDesign

/-- The two signed arrays of a quaternary block construction. -/
structure PhasePair (m : ℕ) (ι : Type*) [Fintype ι] where
  A : Matrix ι ι (ZMod m)
  B : Matrix ι ι (ZMod m)
  signA : SignMatrix A
  signB : SignMatrix B
  cross : ∀ i j, ∑ t,A i t*B j t=∑ t,B i t*A j t
  sumDot : ∀ i j,i≠j → (∑ t,A i t*A j t)+(∑ t,B i t*B j t)=0

private noncomputable def designPair {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι (ZMod m)) (k l : ZMod m) (z : ℕ) (hz : z=0 ∨ z=1)
    (sym : ∀ i j,D i j=D j i) (binary : ∀ i j,D i j=0 ∨ D i j=1)
    (row : ∀ i,∑ j,D i j=k) (dot : ∀ i j,i≠j → ∑ t,D i t*D j t=l)
    (bal : (Fintype.card ι:ZMod m)=2*(z+(k-l))) :
    PhasePair m ι := by
  let A (i j : ι) : ZMod m := 1-(if i=j then 2*(z:ZMod m) else 0)
  let B (i j : ι) : ZMod m := 1-2*D i j
  have sa (i j : ι) : A i j=1 ∨ A i j= -1 := by
    rcases hz with h|h
    · left; simp [A,h]
    · by_cases b : i=j
      · right; simp only [A,h,Nat.cast_one,b,if_true,mul_one]; ring
      · left; simp [A,b]
  have sb (i j : ι) : B i j=1 ∨ B i j= -1 := by
    rcases binary i j with h|h
    · left; simp [B,h]
    · right; simp only [B,h,mul_one]; ring
  have wr (i : ι) : ∑ j,B i j=(Fintype.card ι:ZMod m)-2*k := by
    simp [B,Finset.sum_sub_distrib,← Finset.mul_sum,row]
  have cross (i j : ι) : ∑ t,A i t*B j t=∑ t,B i t*A j t := by
    simp only [A,sub_mul,mul_sub,one_mul,mul_one,ite_mul,mul_ite,zero_mul,mul_zero,
      Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,wr]
    rw [show B j i=B i j by simp only [B,sym j i]]
    ring
  have sumDot (i j : ι) (ne : i≠j) : (∑ t,A i t*A j t)+(∑ t,B i t*B j t)=0 := by
    have aux (t : ι) : A i t*A j t=1-(if i=t then 2*(z:ZMod m) else 0)-(if j=t then 2*(z:ZMod m) else 0) := by
      by_cases h : i=t
      · have g : j≠t := fun g => ne (h.trans g.symm)
        simp [A,h,g]
      · by_cases g : j=t <;> simp [A,h,g]
    have bterm (t : ι) : B i t*B j t=1-2*D i t-2*D j t+4*(D i t*D j t) := by dsimp [B]; ring
    simp only [aux,bterm,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,← Finset.mul_sum,dot i j ne,row,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one]
    linear_combination 2*bal
  exact ⟨A,B,sa,sb,cross,sumDot⟩

/-- The usual real matrix of twice the order. -/
theorem PhasePair.doubled {m : ℕ} {ι : Type*} [Fintype ι] (P : PhasePair m ι) :
    HasMH m (2*Fintype.card ι) := by
  obtain ⟨A,B,sa,sb,cross,sumDot⟩ := P
  let G : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod m) := Matrix.fromBlocks A B B (- (show Matrix ι ι (ZMod m) from A))
  have ok : IsMH G := by
    constructor
    · rintro (i|i) (j|j)
      · exact sa i j
      · exact sb i j
      · exact sb i j
      · change -A i j=1 ∨ -A i j= -1
        rcases sa i j with h|h <;> simp [h]
    · rintro (i|i) (j|j) ne
      all_goals rw [Fintype.sum_sum_type]
      · exact sumDot i j (fun h => ne (h ▸ rfl))
      · change (∑ t,A i t*B j t)+(∑ t,B i t*(-A j t))=0
        simp only [mul_neg,Finset.sum_neg_distrib,cross i j,add_neg_cancel]
      · change (∑ t,B i t*A j t)+(∑ t,(-A i t)*B j t)=0
        simp only [neg_mul,Finset.sum_neg_distrib,cross i j,add_neg_cancel]
      · change (∑ t,B i t*B j t)+(∑ t,(-A i t)*(-A j t))=0
        rw [add_comm]; simpa only [neg_mul_neg] using sumDot i j (fun h => ne (h ▸ rfl))
  simpa only [Fintype.card_sum,two_mul] using hasMH_of_fintype ok

/-- A projective point-hyperplane design over a finite field supplies a
two-block matrix whenever its point count satisfies the balance identity. -/
noncomputable def fieldPair {m : ℕ} (F : Type*) [Field F] [Fintype F] (D z : ℕ)
    (hz : z=0 ∨ z=1)
    (bal : (pointsOfRank (Fintype.card F) (D+2) : ZMod m) =
      2*((z:ZMod m)+(Fintype.card F:ZMod m)^D)) :
    PhasePair m (Points F (D+1)) := by
  classical
  let I := Points F (D+1)
  let A := incidence F (D+1) (ZMod m)
  have card := point_count F (D+1)
  obtain ⟨binary,row,_,dot⟩ := incidence_counts (F:=F) (d:=D+1) (ZMod m)
  have sym (i j : I) : A i j=A j i := by
    change (if i.orthogonal j then _ else _)=(if j.orthogonal i then _ else _)
    rw [Projectivization.orthogonal_comm (v:=i) (w:=j)]
  have divs : (pointsOfRank (Fintype.card F) (D+1):ZMod m)-
      (pointsOfRank (Fintype.card F) D:ZMod m)=(Fintype.card F:ZMod m)^D := by
    simp [pointsOfRank,Finset.sum_range_succ]
  have vb : (Fintype.card I:ZMod m)=2*((z:ZMod m)+(Fintype.card F:ZMod m)^D) := by
    rw [card,bal]
  exact designPair A _ _ z hz sym binary row (by simpa only [Nat.add_sub_cancel] using dot)
    (divs.symm ▸ vb)

/-- A projective point-hyperplane design over a finite field supplies a
two-block matrix whenever its point count satisfies the balance identity. -/
theorem of_field {m : ℕ} (F : Type*) [Field F] [Fintype F] (D z : ℕ)
    (hz : z=0 ∨ z=1)
    (bal : (pointsOfRank (Fintype.card F) (D+2) : ZMod m) =
      2*((z:ZMod m)+(Fintype.card F:ZMod m)^D)) :
    HasMH m (2*pointsOfRank (Fintype.card F) (D+2)) := by
  simpa only [point_count] using (fieldPair F D z hz bal).doubled

/-- A certificate uses only finite ring arithmetic. The dimension is D+1
and is even, making the number of points odd. -/
theorem seed {m : ℕ} (hm : Odd m) (c : ZMod m) (hc : IsUnit c) (D z : ℕ)
    (evenD : Even (D+1)) (hz : z=0 ∨ z=1)
    (bal : (∑ i ∈ Finset.range (D+2), c^i)=2*((z:ZMod m)+c^D)) :
    ∃ n : ℕ, n%4=2 ∧ (n:ZMod m)=4*((z:ZMod m)+c^D) ∧ HasMH m n := by
  classical
  obtain ⟨t,_,pt,t4,tc⟩ := HadamardOddUnitPropagation.prime_mod_four hm hc.unit
    (by decide : Nat.Coprime 1 4) 2
  let : Fact t.Prime := ⟨pt⟩
  have tv : (t:ZMod m)=c := tc.trans hc.unit_spec
  let F := ZMod t
  have card : Fintype.card F=t := ZMod.card t
  have vb : (pointsOfRank t (D+2):ZMod m)=2*((z:ZMod m)+c^D) := by
    simpa only [pointsOfRank,Nat.cast_sum,Nat.cast_pow,tv] using bal
  have H : HasMH m (2*pointsOfRank t (D+2)) := by
    simpa only [card] using of_field F D z hz (by simpa only [card,tv] using vb)
  have oddv := HadamardPrimitiveProjectiveSeed.size_mod_two (t:=t) (by change t%4=1 at t4; omega) (D+2)
  change (pointsOfRank t (D+2))%2=(D+2)%2 at oddv
  obtain ⟨j,hj⟩ := evenD
  exact ⟨_,by omega,by push_cast; rw [vb]; ring,H⟩

#print axioms seed
end HadamardTwoBlockProjective
