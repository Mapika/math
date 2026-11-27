import Unsolved.Papers.HadamardAbelianProduct
import Unsolved.Papers.HadamardPaleyTwo

/-!
# The two Paley four-block arrays from an invariant conference matrix

An index set of four cyclic orbits in the skew case, or two in the
symmetric case, gives an ordinary Hadamard matrix consisting of sixteen
circulants.  We retain the actual circulant words for the Seberry–Yamada
product. Sources and parameter conventions are in
`docs/all-moduli.md`.
-/

namespace HadamardPaleyDevelopedConference
open HadamardModular HadamardConferenceBlock HadamardAbelianProduct
open scoped BigOperators

private theorem develop_of_invariant {G ι : Type*} [AddCommGroup G] [Fintype G]
    [Fintype ι] (E : Fin 4 × G ≃ ι) (A : Matrix ι ι ℤ) (H : IsMH (m:=0) A)
    (inv : ∀ i j x y t, A (E (i,x+t)) (E (j,y+t)) = A (E (i,x)) (E (j,y))) :
    ∃ h : Fin 4 → Fin 4 → G → ℤ, IsMH (m:=0) (develop h) := by
  let h (i j : Fin 4) (s : G) := A (E (i,0)) (E (j,s))
  have entry (i j : Fin 4 × G) : develop h i j = A (E i) (E j) := by
    obtain ⟨i,x⟩ := i
    obtain ⟨j,y⟩ := j
    simpa only [develop,h,add_neg_cancel,sub_eq_add_neg] using inv i j x y (-x)
  refine ⟨h,⟨fun i j => by rw [entry]; exact H.sign _ _,?_⟩⟩
  intro i j ne
  simp_rw [entry]
  exact (E.sum_comp (fun t => A (E i) t * A (E j) t)).trans
    (H.orthogonal _ _ (E.injective.ne ne))

private def doubled {ι : Type*} [DecidableEq ι] (C : Matrix ι ι ℤ) :=
  Matrix.fromBlocks (C+1) (C-1) (C-1) (-(C+1))

private theorem doubled_isMH {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℤ} {q : ℤ} (hc : Conference C q) (hs : C.transpose=C) :
    IsMH (m:=0) (doubled C) := by
  let A := C+1
  let B := C-1
  have flags (i j : ι) : (A i j=1 ∨ A i j= -1) ∧ (B i j=1 ∨ B i j= -1) := by
    by_cases he : i=j
    · subst j; simp [A,B,hc.diag]
    · simp [A,B,he,hc.off i j he]
  have gram : C*C = q • (1 : Matrix ι ι ℤ) := by
    conv_lhs => rhs; rw [← hs]
    ext i j
    by_cases he : i=j
    · subst j; simp [Matrix.mul_apply,hc.norm]
    · simp [Matrix.mul_apply,hc.orthogonal i j he,he]
  have cross : A*B = B*A := by dsimp [A,B]; noncomm_ring
  have diag : A*A+B*B = (2*q+2) • (1 : Matrix ι ι ℤ) := by
    calc
      _ = C*C + C*C + 1 + 1 := by dsimp [A,B]; noncomm_ring
      _ = _ := by rw [gram]; module
  have hg : doubled C*(doubled C).transpose = (2*q+2) • (1 : Matrix (ι⊕ι) (ι⊕ι) ℤ) := by
    change (Matrix.fromBlocks A B B (-A))*(Matrix.fromBlocks A B B (-A)).transpose=_
    have hsA : A.transpose=A := by simp [A,hs]
    have hsB : B.transpose=B := by simp [B,hs]
    simp only [Matrix.fromBlocks_transpose,Matrix.transpose_neg,hsA,hsB,Matrix.fromBlocks_multiply,
      Matrix.neg_mul,Matrix.mul_neg,neg_neg,cross,add_neg_cancel,diag,
      show B*B+A*A = (2*q+2) • 1 by rw [add_comm,diag]]
    rw [← Matrix.fromBlocks_one (l:=ι) (m:=ι),Matrix.fromBlocks_smul]
    simp
  constructor
  · rintro (i|i) (j|j)
    · exact (flags i j).1
    · exact (flags i j).2
    · exact (flags i j).2
    · change -A i j=1 ∨ -A i j= -1
      rcases (flags i j).1 with e|e <;> simp [e]
  · intro i j he
    change ∑ t, (doubled C i t : ℤ) * doubled C j t = 0
    simpa [Matrix.mul_apply,Matrix.one_apply,he] using congrFun (congrFun hg i) j

private theorem skew_isMH {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℤ} {q : ℤ} (hc : Conference C q) (hs : C.transpose= -C) :
    IsMH (m:=0) (C+1) := by
  have gram : C*C.transpose = q • (1 : Matrix ι ι ℤ) := by
    ext i j
    by_cases he : i=j
    · subst j; simp [Matrix.mul_apply,hc.norm]
    · simp [Matrix.mul_apply,hc.orthogonal i j he,he]
  have hg : (C+1)*(C+1).transpose = (q+1) • (1 : Matrix ι ι ℤ) := by
    rw [Matrix.transpose_add,Matrix.transpose_one,add_mul,mul_add,mul_one,one_mul,gram,hs]
    module
  constructor
  · intro i j
    change ((C+(1 : Matrix ι ι ℤ)) i j : ℤ)=1 ∨ ((C+(1 : Matrix ι ι ℤ)) i j : ℤ)= -1
    by_cases h : i=j
    · subst j; simp [hc.diag]
    · simpa [Matrix.one_apply,h] using hc.off i j h
  · intro i j he
    change ∑ t, ((C+(1 : Matrix ι ι ℤ)) i t : ℤ) * (C+(1 : Matrix ι ι ℤ)) j t = 0
    simpa [Matrix.mul_apply,Matrix.one_apply,he,eq_comm] using congrFun (congrFun hg i) j

/-- An invariant conference array in projective orbit coordinates produces
four-by-four developed Hadamard blocks at both Paley denominators. -/
theorem of_conference {p e b : ℕ} [Fact p.Prime] [NeZero b]
    (he : e=2 ∨ e=4) (hb : Odd b) (hp : p+1=e*b)
    (C : Matrix (Fin e × ZMod b) (Fin e × ZMod b) ℤ) (hc : Conference C (p:ℤ))
    (hs : ∀ i j, C j i = quadraticChar (ZMod p) (-1) * C i j)
    (inv : ∀ i j x y t, C (i,x+t) (j,y+t) = C (i,x) (j,y)) :
    ∃ h : Fin 4 → Fin 4 → ZMod b → ℤ, IsMH (m:=0) (develop h) := by
  classical
  obtain ⟨k,hk⟩ := hb
  rcases he with rfl|rfl
  · have ch : quadraticChar (ZMod p) (-1)=1 :=
      (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr (one_ne_zero : (1:ZMod p)≠0))).mpr
        (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega))
    have sym : C.transpose=C := by ext i j; simpa [ch] using hs i j
    let e₀ : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv (m:=2) (n:=2)).symm
    let E := (Equiv.prodCongr e₀ (Equiv.refl (ZMod b))).trans (Equiv.sumProdDistrib ..)
    apply develop_of_invariant E (doubled C) (doubled_isMH hc sym)
    intro i j x y t
    change doubled C (Equiv.sumProdDistrib _ _ _ (e₀ i,x+t))
        (Equiv.sumProdDistrib _ _ _ (e₀ j,y+t)) =
      doubled C (Equiv.sumProdDistrib _ _ _ (e₀ i,x)) (Equiv.sumProdDistrib _ _ _ (e₀ j,y))
    cases e₀ i <;> cases e₀ j <;> simp [doubled,Matrix.one_apply,inv,Prod.mk.injEq]
  · have ch : quadraticChar (ZMod p) (-1)= -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr (fun h =>
        (ZMod.exists_sq_eq_neg_one_iff.mp h) (by omega))
    have skew : C.transpose= -C := by ext i j; simpa [ch] using hs i j
    apply develop_of_invariant (Equiv.refl _) (C+1) (skew_isMH hc skew)
    intro i j x y t
    simp [Matrix.one_apply,inv,Prod.mk.injEq]

#print axioms of_conference
end HadamardPaleyDevelopedConference
