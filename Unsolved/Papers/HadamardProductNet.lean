import Unsolved.Papers.HadamardLineDirections
import Unsolved.Papers.HadamardModularExtension

/-!
# A modular Hadamard matrix from selected directions on a product of affine planes

Pair distinct directions of two affine planes to form parallel classes on
their product. Their incidence counts are those of the classical Latin square
graph. If twice the number of selected classes equals the line size modulo m,
the signed adjacency has zero off-diagonal products. This permits the line
size to share primes with m.
-/
namespace HadamardProductNet
open HadamardLineDirections HadamardModular
open scoped BigOperators

variable {F K : Type*} [Field F] [Field K] [Fintype F] [Fintype K] [DecidableEq F] [DecidableEq K]
variable {m : ℕ}
private abbrev P (F K : Type*) := (F × F) × (K × K)
private def line {T : Type*} [Field T] [DecidableEq T] (l : T) (x y : T × T) : ZMod m :=
  if level (some l) y=level (some l) x then 1 else 0
private theorem row_line {T : Type*} [Field T] [Fintype T] [DecidableEq T] (l : T) (x : T × T) :
    ∑ z,line (m:=m) l x z=Fintype.card T := size_line (some l) _
private theorem dot_line {T : Type*} [Field T] [Fintype T] [DecidableEq T] (l b : T) (x y : T × T) :
    ∑ z,line (m:=m) l x z*line b y z=if l=b then (Fintype.card T:ZMod m)*line l x y else 1 := by
  have h := corr (R:=ZMod m) (some l) (some b) x y
  have e (z) : line (m:=m) l x z*line b y z=
      if level (some l) z=level (some l) x ∧ level (some b) z=level (some b) y then 1 else 0 := by
    by_cases a : level (some l) z=level (some l) x <;>
      by_cases c : level (some b) z=level (some b) y <;> simp [line,a,c]
  simp only [e]
  simpa [line,eq_comm,mul_ite] using h

variable (f : F ↪ K)
private def A (l : F) (x y : P F K) : ZMod m := line l x.1 y.1 * line (f l) x.2 y.2
private def D (x y : P F K) : ZMod m := ∑ l,A f l x y
private abbrev r : ZMod m := Fintype.card F
private abbrev q : ZMod m := (Fintype.card F:ZMod m)*Fintype.card K

omit [Fintype K] in
private theorem sym (x y : P F K) : D (m:=m) f x y=D f y x := by
  unfold D A line
  simp only [eq_comm]
omit [Fintype K] in
private theorem diag (x : P F K) : D (m:=m) f x x=r (F:=F) := by simp [D,A,line,r]

private theorem unique_line {T : Type*} [Field T] [DecidableEq T] {l b : T} {x y : T × T}
    (h : x≠y) (hl : level (some l) x=level (some l) y)
    (hb : level (some b) x=level (some b) y) : l=b := by
  obtain ⟨a,_,ha⟩ := unique_direction x y h
  exact Option.some.inj ((ha _ hl).trans (ha _ hb).symm)

omit [Fintype K] in
private theorem binary (x y : P F K) (hne : x≠y) : D (m:=m) f x y=0 ∨ D (m:=m) f x y=1 := by
  classical
  let hit (l : F) := level (some l) y.1=level (some l) x.1 ∧ level (some (f l)) y.2=level (some (f l)) x.2
  have entry (l) : A (m:=m) f l x y=if hit l then 1 else 0 := by
    by_cases a : level (some l) y.1=level (some l) x.1 <;>
      by_cases b : level (some (f l)) y.2=level (some (f l)) x.2 <;> simp [A,line,hit,a,b]
  by_cases h : ∃ l,hit l
  · obtain ⟨l,hl⟩ := h
    have test (b) : hit b ↔ b=l := by
      refine ⟨fun hh => ?_,fun eq => eq ▸ hl⟩
      by_cases hx : y.1=x.1
      · exact f.injective (unique_line (fun hy => hne (Prod.ext hx hy).symm) hh.2 hl.2)
      · exact unique_line hx hh.1 hl.1
    right; simp [D,entry,test]
  · left; simp [D,entry,show ∀ l,¬hit l from not_exists.mp h]

private theorem rowA (l : F) (x : P F K) : ∑ z,A (m:=m) f l x z=q (F:=F) (K:=K) := by
  rw [Fintype.sum_prod_type]
  simp only [A,← Finset.mul_sum,← Finset.sum_mul,q,row_line]

private theorem dotA (l b : F) (x y : P F K) : ∑ z,A (m:=m) f l x z*A f b y z=
    if l=b then q (F:=F) (K:=K)*A f l x y else 1 := by
  rw [Fintype.sum_prod_type]
  have term (u : F × F) (v : K × K) : A (m:=m) f l x (u,v)*A f b y (u,v)=
      (line l x.1 u*line b y.1 u)*(line (f l) x.2 v*line (f b) y.2 v) := by unfold A; ring
  simp only [term,← Finset.mul_sum,← Finset.sum_mul,dot_line,f.injective.eq_iff]
  by_cases h : l=b <;> simp [h,A,q]
  ring

private theorem rowD (x : P F K) : ∑ z,D (m:=m) f x z=r (F:=F)*q (F:=F) (K:=K) := by
  unfold D; rw [Finset.sum_comm]; simp [rowA,r,nsmul_eq_mul]

private theorem dotD (x y : P F K) : ∑ z,D (m:=m) f x z*D f y z=
    q (F:=F) (K:=K)*D f x y+r (F:=F)*(r (F:=F)-1) := by
  have corr' (l b) : ∑ z,A (m:=m) f l x z*A f b y z =
      1+if l=b then q (F:=F) (K:=K)*A f l x y-1 else 0 := by
    rw [dotA]; split_ifs <;> ring
  calc
    _ = ∑ l,∑ b,∑ z,A f l x z*A f b y z := by
      have expand (z) : D (m:=m) f x z*D f y z=∑ l,∑ b,A f l x z*A f b y z := by
        unfold D; rw [Finset.sum_mul]; simp only [Finset.mul_sum]
      simp only [expand]
      rw [Finset.sum_comm]; congr 1; funext l; rw [Finset.sum_comm]
    _ = _ := by simp [corr',Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,D,r,nsmul_eq_mul]; ring

/-- The two field sizes need only satisfy a relation modulo the target.
Their product is the line size, and there are card F chosen directions. -/
theorem square (f : F ↪ K) (balance : 2*(Fintype.card F:ZMod m)=(Fintype.card F:ZMod m)*Fintype.card K) :
    HasMH m ((Fintype.card F*Fintype.card K)^2) := by
  classical
  let Q := q (m:=m) (F:=F) (K:=K)
  let R := r (m:=m) (F:=F)
  have eq : 2*R=Q := balance
  let U (x y : P F K) := 1-2*D (m:=m) f x y
  let H (x y : P F K) := U x y+if x=y then Q else 0
  have hh : IsMH H := by
    constructor
    · intro x y
      by_cases h : x=y
      · subst y; left; simp [H,U,diag,← eq,R]
      · rcases binary (m:=m) f x y h with e|e
        · left; simp [H,U,h,e]
        · right; simp [H,U,h,e]; ring
    · intro x y h
      have term (z) : H x z*H y z =
          1-2*D f x z-2*D f y z+4*(D f x z*D f y z)+
            (if x=z then Q*U y x else 0)+(if y=z then Q*U x y else 0) := by
        by_cases hx : x=z <;> by_cases hy : y=z <;> simp_all [H,U] <;> ring
      have card : (Fintype.card (P F K):ZMod m)=Q^2 := by simp [P,Q,q,Fintype.card_prod]; ring
      simp only [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,card,rowD,dotD]
      simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,U,sym f y x]
      change Q^2-2*(R*Q)-2*(R*Q)+4*(Q*D f x y+R*(R-1))+Q*(1-2*D f x y)+Q*(1-2*D f x y)=0
      rw [← eq]; ring
  convert hasMH_of_fintype hh using 1
  simp [P,Fintype.card_prod]; ring

#print axioms square
end HadamardProductNet
