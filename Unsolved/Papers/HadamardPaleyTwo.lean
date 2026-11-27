import Unsolved.Papers.HadamardConferenceBlock
import Unsolved.Papers.HadamardModularExtension
import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Paley type II

An order-q finite field with q one modulo four gives a real Hadamard
matrix of order 2(q+1). Here Paley's symmetric conference matrix is
used over any residue ring, including the integers at modulus zero.
-/

namespace HadamardPaleyTwo

open HadamardModular HadamardConferenceBlock

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two-by-two Paley array derived from a symmetric conference matrix. -/
theorem from_conference {C : Matrix ι ι (ZMod m)} {q : ZMod m}
    (hc : Conference C q) (hs : C.transpose=C) : HasMH m (2*Fintype.card ι) := by
  let A := C+1
  let B := C-1
  let H := Matrix.fromBlocks A B B (-A)
  have flags (i j : ι) : (A i j=1 ∨ A i j= -1) ∧ (B i j=1 ∨ B i j= -1) := by
    by_cases he : i=j
    · subst j; simp [A,B,hc.diag]
    · simp [A,B,he,hc.off i j he]
  have gram : C*C = q • (1 : Matrix ι ι (ZMod m)) := by
    conv_lhs => rhs; rw [← hs]
    ext i j
    by_cases he : i=j
    · subst j; simp [Matrix.mul_apply,hc.norm]
    · simp [Matrix.mul_apply,hc.orthogonal i j he,he]
  have cross : A*B = B*A := by dsimp [A,B]; noncomm_ring
  have diag : A*A+B*B = (2*q+2) • (1 : Matrix ι ι (ZMod m)) := by
    calc
      _ = C*C + C*C + 1 + 1 := by dsimp [A,B]; noncomm_ring
      _ = _ := by rw [gram]; module
  have hg : H*H.transpose = (2*q+2) • (1 : Matrix (ι⊕ι) (ι⊕ι) (ZMod m)) := by
    have hsA : A.transpose=A := by simp [A,hs]
    have hsB : B.transpose=B := by simp [B,hs]
    simp only [H,Matrix.fromBlocks_transpose,Matrix.transpose_neg,hsA,hsB,Matrix.fromBlocks_multiply,
      Matrix.neg_mul,Matrix.mul_neg,neg_neg,cross,add_neg_cancel,diag,
      show B*B+A*A = (2*q+2) • 1 by rw [add_comm,diag]]
    rw [← Matrix.fromBlocks_one (l:=ι) (m:=ι),Matrix.fromBlocks_smul]
    simp
  have valid : IsMH H := by
    constructor
    · rintro (i | i) (j | j)
      · exact (flags i j).1
      · exact (flags i j).2
      · exact (flags i j).2
      · rcases (flags i j).1 with e | e <;> simp [H,e]
    · intro i j he
      simpa [Matrix.mul_apply,Matrix.one_apply,he] using congrFun (congrFun hg i) j
  simpa [two_mul] using hasMH_of_fintype valid

/-- Type II over every finite field of order one modulo four. -/
theorem of_field (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ho : ringChar F ≠ 2) (h4 : Fintype.card F % 4=1) :
    HasMH m (2*(Fintype.card F+1)) := by
  have hneg : quadraticChar F (-1)=1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr (by omega))
  have sym : (paley F (ZMod m)).transpose = paley F (ZMod m) := by
    ext (i | i) (j | j) <;> try rfl
    change ((quadraticChar F (i-j) : ℤ) : ZMod m) = _
    rw [show i-j = (-1)*(j-i) by ring,map_mul,hneg,one_mul]
    rfl
  simpa using from_conference (paley_conference F (ZMod m) ho) sym

/-- Paley II at a prime power, with the field cardinality evaluated. -/
theorem prime_power (p k : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hk : k ≠ 0)
    (h4 : p^k % 4=1) : HasMH m (2*(p^k+1)) := by
  classical
  let F := GaloisField p k
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F=p^k := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k hk
  have hchar : ringChar F=p := ringChar.eq F p
  simpa [hcard] using of_field (m:=m) F (by rwa [hchar]) (by rwa [hcard])

#print axioms of_field
#print axioms prime_power

end HadamardPaleyTwo
