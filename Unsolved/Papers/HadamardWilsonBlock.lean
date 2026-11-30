import Unsolved.Papers.HadamardWilsonData
import Unsolved.Papers.HadamardRegularSquare

/-!
STATUS: PARTIAL

# The signed incidence array of Brouwer's symmetric design

The upper block uses affine hyperplane levels. The lower block uses the
projective quadratic-character coefficients and the balanced rows of a Paley
Hadamard matrix. Their combined Gram products give the Wilson–Brouwer design
parameters. See Brouwer, *An infinite series of symmetric designs* (1983),
https://ir.cwi.nl/pub/6553/6553D.pdf.
-/

namespace HadamardWilsonBrouwer
open HadamardProjectiveDesign
open scoped HadamardProjectiveDesign BigOperators
namespace Block

variable {q s : ℕ} [Fact q.Prime]
abbrev Row (q s : ℕ) [Fact q.Prime] := Option (Dirs q s × Bool × ZMod q)
abbrev Col (q s : ℕ) [Fact q.Prime] := Vec q s ⊕ (Dirs q s × Option (ZMod q))

private abbrev W (q n : ℕ) : ℤ := pointsOfRank q n
private theorem rank_succ (q n : ℕ) : W q (n+1)=W q n+(q:ℤ)^n := by
  simp [W,pointsOfRank,Finset.sum_range_succ]
private theorem rank_mul (q n : ℕ) : ((q:ℤ)-1)*W q n = (q:ℤ)^n-1 := by
  induction n with
  | zero => simp [W,pointsOfRank]
  | succ n ih => rw [rank_succ,pow_succ]; linear_combination ih

private abbrev E (j t : ZMod q) := HadamardModSeven.Paley.signSequence (t-j)
private abbrev C (j : ZMod q) (z : Option (ZMod q)) :=
  HadamardRegularSquare.paleyMatrix (ZMod q) (some j) z
private theorem field_char (hq : q%4=3) : ringChar (ZMod q) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; omega
private theorem e_sum (hq : q%4=3) (j : ZMod q) : ∑ t, E j t = -1 :=
  HadamardModSeven.Paley.sign_sum (field_char hq) j
private theorem c_sum (hq : q%4=3) (j : ZMod q) : ∑ z, C j z=0 := by
  simp [Fintype.sum_option,C,HadamardRegularSquare.paleyMatrix,HadamardModSeven.Paley.sign_sum (field_char hq)]
private theorem c_dot (hq : q%4=3) (j l : ZMod q) :
    ∑ z,C j z*C l z = if j=l then (q:ℤ)+1 else 0 := by
  simpa [C] using HadamardRegularSquare.paleyMatrix_gram (ZMod q)
    (field_char hq) (by simpa using hq) (some j) (some l)
private theorem e_dot (hq : q%4=3) (j l : ZMod q) :
    ∑ t,E j t*E l t = (if j=l then (q:ℤ)+1 else 0)-1 := by
  have h := c_dot hq j l
  rw [Fintype.sum_option] at h
  change 1*1+∑ t,E j t*E l t=_ at h
  omega

private def zeroFlag (a : ℤ) : ℤ := if a=0 then 1 else 0
private def signedBool (d : Bool) : ℤ := if d then -1 else 1
private def lower (a u : ℤ) (j : ZMod q) (z : Option (ZMod q)) :=
  -(zeroFlag a)+u*a*C j z

private theorem lower_sum (hq : q%4=3) (a u : ℤ) (j : ZMod q) :
    ∑ z,lower a u j z = -((q:ℤ)+1)*zeroFlag a := by
  simp [lower,Finset.sum_add_distrib,← Finset.mul_sum,c_sum hq]; ring

private theorem lower_dot (hq : q%4=3) (a b u v : ℤ) (j l : ZMod q) :
    ∑ z,lower a u j z*lower b v l z =
      ((q:ℤ)+1)*(zeroFlag a*zeroFlag b) +
      (u*v*(if j=l then (q:ℤ)+1 else 0))*(a*b) := by
  have eq (z) : lower a u j z*lower b v l z =
      zeroFlag a*zeroFlag b - (zeroFlag a*v*b)*C l z -
      (zeroFlag b*u*a)*C j z + (u*v*a*b)*(C j z*C l z) := by unfold lower; ring
  simp only [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,c_sum hq,c_dot hq]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_option,ZMod.card,nsmul_eq_mul,
    Nat.cast_succ,mul_zero,sub_zero]; ring

private def entry (G : Geometry q s) : Row q s → Col q s → ℤ
  | none, .inl _ => 1
  | none, .inr _ => -1
  | some (i,_,j), .inl x => E j (G.level i x)
  | some (i,d,j), .inr (a,z) => lower (G.coeff i a) (signedBool d) j z

private theorem sign (G : Geometry q s) (r : Row q s) (t : Col q s) :
    entry G r t=1 ∨ entry G r t= -1 := by
  rcases r with _|⟨i,d,j⟩ <;> rcases t with x|⟨a,z⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact HadamardModSeven.Paley.sign_values _
  · rcases G.vals i a with h|h|h <;>
      rcases HadamardRegularSquare.paleyMatrix_sign (ZMod q) (some j) z with e|e <;>
      cases d <;> simp [entry,lower,zeroFlag,signedBool,C,h,e]

private theorem dirs_card : Fintype.card (Dirs q s)=pointsOfRank q ((s+1)+1) := by
  simpa only [ZMod.card] using point_count (ZMod q) (s+1)

private theorem vec_card : Fintype.card (Vec q s)=q^((s+1)+1) := by
  simp [Vec]

private theorem row_sum (G : Geometry q s) (hq : q%4=3) (r : Row q s) :
    ∑ t,entry G r t=1-2*W q ((s+1)+1) := by
  rw [Fintype.sum_sum_type]
  cases r with
  | none =>
    simp only [entry,Finset.sum_const,Finset.card_univ,vec_card,Fintype.card_prod,dirs_card,
      Fintype.card_option,ZMod.card,nsmul_eq_mul]
    push_cast
    linear_combination -rank_mul q ((s+1)+1)
  | some r =>
    obtain ⟨i,d,j⟩ := r
    simp only [entry,Fintype.sum_prod_type,lower_sum hq,← Finset.mul_sum,zeroFlag,G.zeros,
      G.single i (E j),e_sum hq]
    linear_combination 2*rank_succ q (s+1) - rank_mul q (s+1)

private theorem first_dot (G : Geometry q s) (hq : q%4=3) (i : Dirs q s) (d : Bool) (j : ZMod q) :
    ∑ t,entry G none t*entry G (some (i,d,j)) t =
      ((q:ℤ)+1)*W q (s+1)-(q:ℤ)^(s+1) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,entry,one_mul,neg_one_mul,
    Finset.sum_neg_distrib,lower_sum hq,← Finset.mul_sum,zeroFlag,G.zeros,G.single i (E j),e_sum hq]
  ring

private theorem flag_square (G : Geometry q s) (i a : Dirs q s) :
    G.coeff i a*G.coeff i a = 1-zeroFlag (G.coeff i a) := by
  rcases G.vals i a with h|h|h <;> simp [zeroFlag,h]

private theorem same_dir (G : Geometry q s) (hq : q%4=3) (i : Dirs q s) (d e : Bool) (j l : ZMod q)
    (hne : (d,j)≠(e,l)) :
    ∑ t,entry G (some (i,d,j)) t*entry G (some (i,e,l)) t =
      ((q:ℤ)+1)*W q (s+1)-(q:ℤ)^(s+1) := by
  have flags (a) : zeroFlag (G.coeff i a)*zeroFlag (G.coeff i a)=zeroFlag (G.coeff i a) := by
    simp [zeroFlag]
  have zsum : ∑ a,zeroFlag (G.coeff i a)=W q (s+1) := G.zeros i
  have top := G.single i (fun x => E j x*E l x)
  rw [e_dot hq] at top
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,entry,lower_dot hq,top,flags,Finset.sum_add_distrib,
    ← Finset.mul_sum,flag_square,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    dirs_card,zsum]
  by_cases h : j=l
  · subst l
    cases d <;> cases e <;> simp_all [signedBool] <;>
      linear_combination -((q:ℤ)+1)*rank_succ q (s+1)
  · simp [h]; ring

private theorem diff_dir (G : Geometry q s) (hq : q%4=3) (i k : Dirs q s) (hne : i≠k)
    (d e : Bool) (j l : ZMod q) :
    ∑ t,entry G (some (i,d,j)) t*entry G (some (k,e,l)) t =
      ((q:ℤ)+1)*W q (s+1)-(q:ℤ)^(s+1) := by
  have flags (a) : zeroFlag (G.coeff i a)*zeroFlag (G.coeff k a)=
      (if G.coeff i a=0 ∧ G.coeff k a=0 then (1:ℤ) else 0) := by
    by_cases ha : G.coeff i a=0 <;> by_cases hb : G.coeff k a=0 <;> simp [zeroFlag,ha,hb]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,entry,lower_dot hq,G.pair i k hne (E j) (E l),
    e_sum hq,flags,Finset.sum_add_distrib,← Finset.mul_sum,G.bothZeros i k hne,G.orth i k hne,
    mul_zero,add_zero,pow_succ]
  linear_combination -((q:ℤ)+1)*rank_succ q s

private theorem dot (G : Geometry q s) (hq : q%4=3) (r t : Row q s) (hne : r≠t) :
    ∑ z,entry G r z*entry G t z=((q:ℤ)+1)*W q (s+1)-(q:ℤ)^(s+1) := by
  rcases r with _|⟨i,d,j⟩ <;> rcases t with _|⟨k,e,l⟩
  · exact (hne rfl).elim
  · exact first_dot G hq k e l
  · simpa only [mul_comm] using first_dot G hq i d j
  · by_cases h : i=k
    · subst k
      exact same_dir G hq i d e j l (fun h => hne (by rw [show (d,j)=(e,l) from h]))
    · exact diff_dir G hq i k h d e j l

private theorem row_count_eq : Fintype.card (Row q s)=1+2*q*pointsOfRank q ((s+1)+1) := by
  simp [Row,dirs_card]; ring

private theorem col_count_eq : Fintype.card (Col q s)=1+2*q*pointsOfRank q ((s+1)+1) := by
  simp only [Col,Fintype.card_sum,Fintype.card_prod,vec_card,dirs_card,Fintype.card_option,ZMod.card]
  suffices h : (q:ℤ)^((s+1)+1)+W q ((s+1)+1)*(q+1)=1+2*q*W q ((s+1)+1) by
    exact_mod_cast h
  linear_combination -rank_mul q ((s+1)+1)

end Block

open Block in
/-- The affine/projective array gives a square binary incidence matrix, with
its row weight and distinct-row intersection computed over the integers. -/
theorem incidence_of_geometry {q s : ℕ} [Fact q.Prime] (hq : q%4=3)
    (G : Geometry q s) : Incidence q (s+2) := by
  classical
  let v := 1+2*q*pointsOfRank q ((s+1)+1)
  let rows : Fin v ≃ Row q s := (Fintype.equivFinOfCardEq row_count_eq).symm
  let cols : Fin v ≃ Col q s := (Fintype.equivFinOfCardEq col_count_eq).symm
  let A (r : Row q s) (t : Col q s) : ℤ := if entry G r t=1 then 1 else 0
  have b (r t) : 2*A r t = 1+entry G r t := by
    rcases sign G r t with h|h <;> simp [A,h]
  have card : (Fintype.card (Col q s) : ℤ)=1+2*q*W q ((s+1)+1) := by
    exact_mod_cast (col_count_eq (q:=q) (s:=s))
  refine ⟨fun r t => A (rows r) (cols t),?_,?_,?_⟩
  · intro r t
    dsimp [A]
    split <;> simp
  · intro i
    rw [cols.sum_comp]
    have eq := Finset.sum_congr (s₁ :=Finset.univ) rfl (fun t _ => b (rows i) t)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,row_sum G hq] at eq
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,card] at eq
    change ∑ t, A (rows i) t=(q:ℤ)^((s+1)+1)
    linarith [rank_mul q ((s+1)+1)]
  · intro i j hij
    have prod (t) : 4*(A (rows i) t*A (rows j) t) = 1+entry G (rows i) t+
        entry G (rows j) t+entry G (rows i) t*entry G (rows j) t := by
      calc
        _ = (2*A (rows i) t)*(2*A (rows j) t) := by ring
        _ = _ := by rw [b,b]; ring
    have eq := Finset.sum_congr (s₁ :=Finset.univ) rfl (fun t _ => prod t)
    simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_one,card,row_sum G hq,dot G hq _ _ (rows.injective.ne hij)] at eq
    rw [rank_succ q (s+1)] at eq
    have reindex := cols.sum_comp (fun t => A (rows i) t*A (rows j) t)
    change 2*(∑ t,A (rows i) (cols t)*A (rows j) (cols t))=(q:ℤ)^(s+1)*(q-1)
    rw [reindex]
    linarith [rank_mul q (s+1)]

#print axioms incidence_of_geometry
end HadamardWilsonBrouwer
