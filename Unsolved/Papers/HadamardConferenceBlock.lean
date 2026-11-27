import Unsolved.Papers.HadamardCharacterBlock

/-!
# Conference matrices with balanced incidence blocks

Let `C` be a conference matrix of row norm `q` and let `Q` be a square
sign matrix of order `v` with zero row and column sums and a constant
inner product between distinct rows. In any commutative ring satisfying
`q * (v - 1) = 1`, the block matrix `C ⊗ J + I ⊗ Q` is a modular Hadamard
matrix. The incidence version starts with constant point degrees, block
sizes and pair counts. This formalizes the finite matrix step in the
prime-modulus construction. Kuperberg's symmetric-design framework is
described at https://doi.org/10.1002/jcd.21522.
-/

namespace HadamardConferenceBlock

open scoped BigOperators
open HadamardCharacterBlock (block)

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommRing R]

/-- The two row Gram conditions of a conference matrix, with its entry values. -/
structure Conference (C : Matrix ι ι R) (q : R) : Prop where
  diag : ∀ i, C i i = 0
  off : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1
  norm : ∀ i, ∑ t, C i t * C i t = q
  orthogonal : ∀ i j, i ≠ j → ∑ t, C i t * C j t = 0

/-- The balanced signed incidence matrix and its distinct-row inner product. -/
structure Balanced (Q : Matrix κ κ R) (b : R) : Prop where
  sign : ∀ i j, Q i j = 1 ∨ Q i j = -1
  row : ∀ i, ∑ t, Q i t = 0
  col : ∀ j, ∑ t, Q t j = 0
  pairs : ∀ i j, i ≠ j → ∑ t, Q i t * Q j t = b

private theorem sign_square {z : R} (h : z = 1 ∨ z = -1) : z * z = 1 := by
  rcases h with rfl | rfl <;> simp

/-- Summing a Gram row determines its off-diagonal value. The witness `i`
keeps the statement valid for empty index types as well. -/
theorem Balanced.parameter {Q : Matrix κ κ R} {b q : R} (h : Balanced Q b) (i : κ)
    (hq : q * ((Fintype.card κ : R) - 1) = 1) : (Fintype.card κ : R)*q + b = 0 := by
  classical
  let v : R := Fintype.card κ
  have row (j : κ) : ∑ t, Q i t * Q j t = b + if i = j then v-b else 0 := by
    by_cases e : i = j
    · subst j
      simp [v, fun t => sign_square (h.sign i t)]
    · simp [e,h.pairs i j e]
  have hsum : ∑ j, ∑ t, Q i t * Q j t = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum,h.col]
  simp only [row,Finset.sum_add_distrib] at hsum
  simp [nsmul_eq_mul,v] at hsum
  linear_combination q*hsum - b*hq

/-- All rows of the signed block construction obey the full modular Gram formula. -/
theorem conference_block [DecidableEq ι] [DecidableEq κ] {C : Matrix ι ι R}
    {Q : Matrix κ κ R} {q b : R} (hC : Conference C q) (hQ : Balanced Q b)
    (hq : q * ((Fintype.card κ : R) - 1) = 1) :
    (∀ i j, block C Q i j = 1 ∨ block C Q i j = -1) ∧
    ∀ i j, ∑ t, block C Q i t * block C Q j t =
      if i = j then (Fintype.card (ι × κ) : R) else 0 := by
  have hs (i j : ι × κ) : block C Q i j = 1 ∨ block C Q i j = -1 := by
    by_cases e : i.1 = j.1
    · simpa [block,e,hC.diag] using hQ.sign i.2 j.2
    · simpa [block,e] using hC.off _ _ e
  refine ⟨hs, ?_⟩
  rintro ⟨a,x⟩ ⟨c,y⟩
  by_cases eq : (a,x) = (c,y)
  · rw [if_pos eq,← eq]
    simp [fun t => sign_square (hs (a,x) t)]
  rw [if_neg eq,Fintype.sum_prod_type]
  let v : R := Fintype.card κ
  by_cases e : a = c
  · subst c
    have xy : x ≠ y := fun ex => eq (ex ▸ rfl)
    have row (u : ι) : ∑ t, block C Q (a,x) (u,t) * block C Q (a,y) (u,t) =
        v*(C a u*C a u) + if a=u then b else 0 := by
      by_cases au : a = u
      · subst u; simp [block,hC.diag,hQ.pairs x y xy]
      · simp [block,au,v,nsmul_eq_mul]
    simp only [row,Finset.sum_add_distrib,← Finset.mul_sum,hC.norm]
    simpa [v] using hQ.parameter x hq
  · have row (u : ι) : ∑ t, block C Q (a,x) (u,t) * block C Q (c,y) (u,t) =
        v*(C a u*C c u) := by
      by_cases au : a = u
      · subst u; simp [block,hC.diag,Ne.symm e,← Finset.sum_mul,hQ.row]
      · by_cases cu : c = u
        · subst u; simp [block,hC.diag,au,← Finset.mul_sum,hQ.row]
        · simp [block,au,cu,v,nsmul_eq_mul]
    simp [row,← Finset.mul_sum,hC.orthogonal a c e]

/-- Convert a binary incidence matrix to the signed incidence matrix. -/
def signed (D : Matrix κ κ R) : Matrix κ κ R := fun i j => 1 - 2*D i j

/-- A square incidence design with `2k=v` in the coefficient ring gives
the balanced sign block, with distinct-row correlation `4λ−4k+v`. -/
theorem signed_incidence {D : Matrix κ κ R} {k l : R}
    (binary : ∀ i j, D i j = 0 ∨ D i j = 1)
    (row : ∀ i, ∑ t, D i t = k) (col : ∀ j, ∑ t, D t j = k)
    (pair : ∀ i j, i ≠ j → ∑ t, D i t * D j t = l)
    (balance : 2*k = Fintype.card κ) : Balanced (signed D) (4*l-4*k+Fintype.card κ) := by
  constructor
  · intro i j
    rcases binary i j with h | h
    · left; simp [signed,h]
    · right; rw [signed,h]; ring
  · intro i; simp [signed,Finset.sum_sub_distrib,← Finset.mul_sum,row,balance]
  · intro j; simp [signed,Finset.sum_sub_distrib,← Finset.mul_sum,col,balance]
  · intro i j e
    have entry (t : κ) : signed D i t * signed D j t =
        4*(D i t * D j t) - 2*D i t - 2*D j t + 1 := by unfold signed; ring
    simp only [entry,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,pair i j e,row]
    simp
    ring

section Paley

variable (F R : Type*) [Field F] [Fintype F] [DecidableEq F] [CommRing R]

/-- Border the quadratic-character table by a zero corner and two unit borders. -/
def paley : Matrix (Option F) (Option F) R
  | none, none => 0
  | none, some _ | some _, none => 1
  | some i, some j => (quadraticChar F (j-i) : R)

/-- The bordered Paley table of every odd finite field has conference norm
equal to the cardinality of the field, after reduction in any coefficient ring. -/
theorem paley_conference (ho : ringChar F ≠ 2) :
    Conference (paley F R) (Fintype.card F : R) := by
  have balance (i : F) : ∑ t, (quadraticChar F (t-i) : R) = 0 := by
    have h := ((Equiv.subRight i).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero ho)
    change (∑ t, quadraticChar F (t-i)) = 0 at h
    rw [← Int.cast_sum,h,Int.cast_zero]
  have square (i t : F) : (quadraticChar F (t-i) : R) * (quadraticChar F (t-i) : R) =
      1 - if i=t then 1 else 0 := by
    by_cases e : i=t
    · subst t; simp
    · rcases quadraticChar_dichotomy (sub_ne_zero.mpr (Ne.symm e)) with h | h <;>
        rw [h,if_neg e] <;> simp
  constructor
  · rintro (_ | i) <;> simp [paley]
  · rintro (_ | i) (_ | j) h <;> try contradiction
    · exact Or.inl rfl
    · exact Or.inl rfl
    · rcases quadraticChar_dichotomy (sub_ne_zero.mpr (fun e => h (congrArg some e.symm))) with hp | hn
      · left; simp [paley,hp]
      · right; simp [paley,hn]
  · rintro (_ | i)
    · simp [Fintype.sum_option,paley]
    · simp only [Fintype.sum_option,paley,one_mul,square,Finset.sum_sub_distrib]
      simp
  · rintro (_ | i) (_ | j) h <;> try contradiction
    · simp only [Fintype.sum_option,paley,zero_add,one_mul,mul_one,balance]
    · simp only [Fintype.sum_option,paley,mul_zero,zero_add,mul_one,balance]
    · have e : i ≠ j := fun e => h (congrArg some e)
      simp only [Fintype.sum_option,paley,mul_one,← Int.cast_mul,← Int.cast_sum,
        HadamardModSeven.Paley.character_correlation ho i j e,Int.cast_neg,Int.cast_one,add_neg_cancel]

/-- The projective-design step with both matrices specified: the outer matrix
is the actual bordered quadratic-character table and the diagonal blocks
are the signed incidence matrix `J−2D`. -/
theorem paley_incidence_block [DecidableEq κ] (ho : ringChar F ≠ 2)
    {D : Matrix κ κ R} {k l : R}
    (binary : ∀ i j, D i j = 0 ∨ D i j = 1)
    (row : ∀ i, ∑ t, D i t = k) (col : ∀ j, ∑ t, D t j = k)
    (pair : ∀ i j, i ≠ j → ∑ t, D i t * D j t = l)
    (balance : 2*k = Fintype.card κ)
    (hq : (Fintype.card F : R) * ((Fintype.card κ : R) - 1) = 1) :
    let M := block (paley F R) (signed D)
    (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    ∀ i j, ∑ t, M i t * M j t =
      if i = j then (Fintype.card (Option F × κ) : R) else 0 :=
  conference_block (paley_conference F R ho) (signed_incidence binary row col pair balance) hq

end Paley

#print axioms conference_block
#print axioms signed_incidence
#print axioms paley_conference
#print axioms paley_incidence_block

end HadamardConferenceBlock
