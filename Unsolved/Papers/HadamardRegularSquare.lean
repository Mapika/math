import Unsolved.Papers.HadamardModSevenPaley

/-!
# A regular Hadamard matrix at the square of a Hadamard order

Signing rows and columns of the Kronecker square of an order-`t` Hadamard
matrix gives every row sum `t`. The negated matrix supplies a modular extension
block when `t ≡ −1`. The sign and Gram calculations hold over a commutative ring.
-/

namespace HadamardRegularSquare
open scoped BigOperators

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The row and column signs are the seed entries indexed by the pair. -/
def regularSquare (H : Matrix ι ι R) : Matrix (ι × ι) (ι × ι) R :=
  fun i j => H i.1 i.2 * H i.1 j.1 * (H i.2 j.2 * H j.1 j.2)

private theorem mul_sign {a b : R} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a*b = 1 ∨ a*b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private theorem sign_square {a : R} (ha : a = 1 ∨ a = -1) : a*a = 1 := by
  rcases ha with rfl | rfl <;> simp

omit [Fintype ι] [DecidableEq ι] in
theorem regularSquare_sign (H : Matrix ι ι R) (hs : ∀ i j, H i j = 1 ∨ H i j = -1)
    (i j : ι × ι) : regularSquare H i j = 1 ∨ regularSquare H i j = -1 :=
  mul_sign (mul_sign (hs _ _) (hs _ _)) (mul_sign (hs _ _) (hs _ _))

theorem regularSquare_row (H : Matrix ι ι R) (hs : ∀ i j, H i j = 1 ∨ H i j = -1)
    (hg : ∀ i j, ∑ t, H i t * H j t = if i = j then (Fintype.card ι : R) else 0)
    (i : ι × ι) : ∑ t, regularSquare H i t = (Fintype.card ι : R) := by
  obtain ⟨a,b⟩ := i
  simp only [Fintype.sum_prod_type, regularSquare, ← Finset.mul_sum, hg]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [sign_square (hs a b), one_mul]

theorem regularSquare_gram (H : Matrix ι ι R) (hs : ∀ i j, H i j = 1 ∨ H i j = -1)
    (hg : ∀ i j, ∑ t, H i t * H j t = if i = j then (Fintype.card ι : R) else 0)
    (i j : ι × ι) : ∑ t, regularSquare H i t * regularSquare H j t =
      if i = j then (Fintype.card ι : R)^2 else 0 := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ u, ∑ v, ((H a b * H c d) * (H a u * H c u)) * (H b v * H d v) := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      calc
        _ = ((H a b * H c d) * (H a u * H c u)) * (H b v * H d v) * (H u v * H u v) := by
          unfold regularSquare
          ring
        _ = _ := by rw [sign_square (hs u v), mul_one]
    _ = (H a b * H c d) * (∑ u, H a u * H c u) * (∑ v, H b v * H d v) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = _ := by
      rw [hg, hg]
      by_cases h₁ : a = c <;> by_cases h₂ : b = d
      · subst c
        subst d
        simp [sign_square (hs a b), pow_two]
      · simp [h₂]
      · simp [h₁]
      · simp [h₁]

/-- The standard integer Paley type-I matrix. Its orthogonality here is
integral, including when it is subsequently reduced at a different modulus. -/
def paleyMatrix (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option F) (Option F) ℤ
  | some i, some j => HadamardModSeven.Paley.signSequence (j-i)
  | _, _ => 1

theorem paleyMatrix_sign (F : Type*) [Field F] [Fintype F] [DecidableEq F] (i j : Option F) :
    paleyMatrix F i j = 1 ∨ paleyMatrix F i j = -1 := by
  cases i <;> cases j <;> first | exact Or.inl rfl | exact HadamardModSeven.Paley.sign_values _

theorem paleyMatrix_gram (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hc : ringChar F ≠ 2) (h4 : Fintype.card F % 4 = 3) (i j : Option F) :
    ∑ t, paleyMatrix F i t * paleyMatrix F j t =
      if i = j then (Fintype.card (Option F) : ℤ) else 0 := by
  by_cases h : i = j
  · subst j
    simp [fun t => sign_square (paleyMatrix_sign F i t)]
  rw [if_neg h]
  cases i with
  | none =>
    cases j with
    | none => exact (h rfl).elim
    | some j => simp [Fintype.sum_option, paleyMatrix, HadamardModSeven.Paley.sign_sum hc]
  | some i =>
    cases j with
    | none => simp [Fintype.sum_option, paleyMatrix, HadamardModSeven.Paley.sign_sum hc]
    | some j =>
      simp [Fintype.sum_option, paleyMatrix,
        HadamardModSeven.Paley.sign_correlation hc h4 i j (fun e => h (congrArg some e))]

/-- An actual modular extension block from any ordinary Hadamard seed whose
order is minus one modulo the requested modulus. -/
theorem extension_block (m : ℕ) (H : Matrix ι ι ℤ)
    (hs : ∀ i j, H i j = 1 ∨ H i j = -1)
    (hg : ∀ i j, ∑ t, H i t * H j t = if i = j then (Fintype.card ι : ℤ) else 0)
    (hm : (Fintype.card ι : ZMod m) = -1) :
    ∃ B : Matrix (ι × ι) (ι × ι) (ZMod m),
      (∀ i j, B i j = 1 ∨ B i j = -1) ∧
      (∀ i, ∑ t, B i t = 1) ∧
      (∀ i j, i ≠ j → ∑ t, B i t * B j t = 0) ∧ (Fintype.card (ι × ι) : ZMod m) = 1 := by
  let B : Matrix (ι × ι) (ι × ι) (ZMod m) := fun i t => -((regularSquare H i t : ℤ) : ZMod m)
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i j
    rcases regularSquare_sign H hs i j with he | he <;> simp [B, he]
  · intro i
    simp [B, Finset.sum_neg_distrib, ← Int.cast_sum, regularSquare_row H hs hg, hm]
  · intro i j hij
    simp [B, ← Int.cast_mul, ← Int.cast_sum, regularSquare_gram H hs hg, hij]
  · simp [Fintype.card_prod, hm]

#print axioms regularSquare_gram
#print axioms paleyMatrix_gram
#print axioms extension_block

end HadamardRegularSquare
