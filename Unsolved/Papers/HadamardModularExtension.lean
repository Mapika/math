import Unsolved.Papers.HadamardCharacterBlock
import Unsolved.Papers.HadamardRegularSquare

/-!
# Modular Hadamard extension at an arbitrary modulus

Kuperberg's signed and incidence-block extension holds over every residue
ring, including the integer case `m = 0`. Here it combines with the
two-character block and regular Hadamard square to give the two extension
steps used in the asymptotic proof. The specialization at seven agrees
with the existing Problem 11 certificate.
-/

namespace HadamardModular
open scoped BigOperators

variable {m : ℕ}

/-- A square matrix whose entries are the two sign residues. -/
def SignMatrix {ι : Type*} (H : Matrix ι ι (ZMod m)) : Prop :=
  ∀ i j, H i j = 1 ∨ H i j = -1

/-- Pairwise orthogonality of distinct sign rows modulo the given modulus. -/
structure IsMH {ι : Type*} [Fintype ι] (H : Matrix ι ι (ZMod m)) : Prop where
  sign : SignMatrix H
  orthogonal : ∀ i j, i ≠ j → ∑ t, H i t * H j t = 0

/-- Existence of an order-`n` modular Hadamard matrix. -/
def HasMH (m n : ℕ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) (ZMod m), IsMH H

private theorem sign_sq {a : ZMod m} (h : a = 1 ∨ a = -1) : a * a = 1 := by
  rcases h with rfl | rfl <;> norm_num

private theorem sign_mul {a b : ZMod m} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- Including the diagonal gives the usual modular Gram identity. -/
theorem IsMH.gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι (ZMod m)} (h : IsMH H) (i j : ι) :
    ∑ t, H i t * H j t = if i = j then (Fintype.card ι : ZMod m) else 0 := by
  split_ifs with hij
  · subst j
    simp [fun t => sign_sq (h.sign i t)]
  · exact h.orthogonal i j hij

/-- The residue-ring definition is equivalent to the entrywise integer
definition `H Hᵀ ≡ n I (mod m)` for a matrix of actual signs. -/
theorem hasMH_iff_integer (m n : ℕ) : HasMH m n ↔
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, (H * H.transpose) i j ≡ (if i = j then (n : ℤ) else 0) [ZMOD m] := by
  classical
  constructor
  · rintro ⟨M, hM⟩
    let H : Matrix (Fin n) (Fin n) ℤ := fun i j => if M i j = 1 then 1 else -1
    have lift (i j : Fin n) : (H i j : ZMod m) = M i j := by
      by_cases hp : M i j = 1
      · simp [H, hp]
      · simp only [H, if_neg hp, Int.cast_neg, Int.cast_one]
        exact ((hM.sign i j).resolve_left hp).symm
    refine ⟨H, fun i j => ?_, fun i j => ?_⟩
    · by_cases hp : M i j = 1 <;> simp [H, hp]
    · apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
      simpa [Matrix.mul_apply, Int.cast_ite, lift] using hM.gram i j
  · rintro ⟨H, hs, hg⟩
    refine ⟨fun i j => (H i j : ZMod m), fun i j => ?_, ?_⟩
    · rcases hs i j with hp | hn
      · exact Or.inl (by simp [hp])
      · exact Or.inr (by simp [hn])
    · intro i j hij
      simpa [Matrix.mul_apply, hij] using
        (ZMod.intCast_eq_intCast_iff _ _ m).mpr (hg i j)

/-- Relabel any finite square index set by its cardinal. -/
theorem hasMH_of_fintype {ι : Type*} [Fintype ι] {H : Matrix ι ι (ZMod m)}
    (h : IsMH H) : HasMH m (Fintype.card ι) := by
  classical
  let e := (Fintype.equivFin ι).symm
  refine ⟨fun i j => H (e i) (e j), fun i j => h.sign _ _, ?_⟩
  intro i j hij
  exact (e.sum_comp (fun t => H (e i) t * H (e j) t)).trans
    (h.orthogonal _ _ (fun eq => hij (e.injective eq)))

/-- Make the first row and column all ones by signed row and column multipliers. -/
theorem normalized {n : ℕ} (h : HasMH m (n+1)) :
    ∃ H : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m),
      IsMH H ∧ (∀ j, H 0 j = 1) ∧ (∀ i, H i 0 = 1) := by
  obtain ⟨M, hM⟩ := h
  let col := fun j => M 0 j * M 0 0
  let H : Matrix _ _ (ZMod m) := fun i j => M i 0 * M i j * col j
  have hc j := sign_mul (hM.sign 0 j) (hM.sign 0 0)
  refine ⟨H, ⟨fun i j => sign_mul (sign_mul (hM.sign i 0) (hM.sign i j)) (hc j), ?_⟩, ?_, ?_⟩
  · intro i j hij
    calc
      ∑ t, H i t * H j t = ∑ t, (M i 0 * M j 0) * (M i t * M j t) := by
        apply Finset.sum_congr rfl
        intro t _
        dsimp only [H]
        calc
          _ = (M i 0 * M j 0) * (M i t * M j t) * (col t * col t) := by ring
          _ = _ := by rw [show col t * col t = 1 from sign_sq (hc t), mul_one]
      _ = 0 := by rw [← Finset.mul_sum, hM.orthogonal i j hij, mul_zero]
  · intro j
    change M 0 0 * M 0 j * (M 0 j * M 0 0) = 1
    calc
      _ = (M 0 0 * M 0 0) * (M 0 j * M 0 j) := by ring
      _ = _ := by rw [sign_sq (hM.sign 0 0), sign_sq (hM.sign 0 j), mul_one]
  · intro i
    change M i 0 * M i 0 * (M 0 0 * M 0 0) = 1
    rw [sign_sq (hM.sign i 0), sign_sq (hM.sign 0 0), mul_one]

private def joined {n : ℕ} {ι : Type*} (H : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m))
    (S : Matrix ι ι (ZMod m)) : Matrix (Fin n ⊕ ι) (Fin n ⊕ ι) (ZMod m)
  | .inl i, .inl j => H i.succ j.succ
  | .inr i, .inr j => S i j
  | _, _ => 1

/-- The sign form of the construction. The lower-right block has row sum one
and off-diagonal row product equal to minus the seed's core size. -/
theorem extend_sign {n : ℕ} {ι : Type*} [Fintype ι] (h : HasMH m (n+1))
    (S : Matrix ι ι (ZMod m)) (hs : SignMatrix S)
    (hrow : ∀ i, ∑ t, S i t = 1)
    (hpair : ∀ i j, i ≠ j → ∑ t, S i t * S j t = -(n : ZMod m))
    (hcard : (Fintype.card ι : ZMod m) = 1) :
    HasMH m (n + Fintype.card ι) := by
  obtain ⟨H, hH, hfirst, hcol⟩ := normalized h
  have hcore (i : Fin n) : 1 + (∑ t : Fin n, H i.succ t.succ) = 0 := by
    simpa [Fin.sum_univ_succ, hcol, hfirst] using hH.orthogonal i.succ 0 i.succ_ne_zero
  have hcores (i j : Fin n) (hij : i ≠ j) :
      1 + (∑ t : Fin n, H i.succ t.succ * H j.succ t.succ) = 0 := by
    simpa [Fin.sum_univ_succ, hcol] using hH.orthogonal i.succ j.succ
      (fun hh => hij (Fin.succ_inj.mp hh))
  have hnew : IsMH (joined H S) := by
    constructor
    · rintro (i | i) (j | j)
      · exact hH.sign _ _
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact hs _ _
    · rintro (i | i) (j | j) hij
      · simpa [Fintype.sum_sum_type, joined, hcard, add_comm] using
          hcores i j (fun e => hij (congrArg Sum.inl e))
      · simpa [Fintype.sum_sum_type, joined, hrow, add_comm] using hcore i
      · simpa [Fintype.sum_sum_type, joined, hrow, add_comm] using hcore j
      · simp [Fintype.sum_sum_type, joined, hpair i j (fun e => hij (congrArg Sum.inr e))]
  simpa using hasMH_of_fintype hnew

/-- Kuperberg's extension in incidence form. The assumptions are exactly
`v ≡ k ≡ 1` and `4λ ≡ 4 − (n+1)` for the order-`n+1` seed. -/
theorem extend {n : ℕ} {ι : Type*} [Fintype ι] (h : HasMH m (n+1))
    (D : Matrix ι ι (ZMod m)) (hD : ∀ i j, D i j = 0 ∨ D i j = 1)
    (hrow : ∀ i, ∑ t, D i t = 1)
    (hpair : ∀ i j, i ≠ j → 4 * (∑ t, D i t * D j t) = 4 - ((n+1 : ℕ) : ZMod m))
    (hcard : (Fintype.card ι : ZMod m) = 1) :
    HasMH m (n + Fintype.card ι) := by
  let S := fun i j => 2 * D i j - 1
  apply extend_sign h S _ _ _ hcard
  · intro i j
    rcases hD i j with hz | ho <;> norm_num [S, *]
  · intro i
    norm_num [S, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow, hcard]
  · intro i j hij
    calc
      ∑ t, S i t * S j t =
        ∑ t, (4 * (D i t * D j t) - 2 * D i t - 2 * D j t + 1) := by
          apply Finset.sum_congr rfl
          intro t _
          dsimp only [S]
          ring
      _ = -(n : ZMod m) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hrow, hcard,
          hpair i j hij, Nat.cast_add, Nat.cast_one]
        ring


/-- Compatibility with the specialized order-seven existence definition. -/
theorem hasMH_seven_iff (n : ℕ) : HasMH 7 n ↔ HadamardModSeven.HasMH n :=
  (hasMH_iff_integer 7 n).trans (HadamardModSeven.hasMH_iff_integer n).symm

open HadamardCharacterBlock in
/-- Two skew character tables supply a step at any modulus dividing their
product of cardinalities minus one. -/
theorem character_step {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {P : Matrix ι ι (ZMod m)} {Q : Matrix κ κ (ZMod m)}
    (hP : HadamardCharacterBlock.SkewCore P) (hQ : HadamardCharacterBlock.SkewCore Q)
    (hc : (Fintype.card ι : ZMod m) * Fintype.card κ = 1) {n : ℕ} (h : HasMH m (n+1))
    (hr : (n : ZMod m) = Fintype.card κ) : HasMH m (n + Fintype.card ι * Fintype.card κ) := by
  have hreg := regular_spec hQ
  have hi := extend_sign h (block P (regular Q)) (block_sign hP hreg) (block_row hP hreg)
      (fun i j hij => by simpa [hr] using block_pairs hP hreg hc i j hij)
      (by simpa [Fintype.card_prod] using hc)
  simpa using hi

/-- Prime Paley blocks give an increment of `p*q-1` to the seed order. -/
theorem prime_character_step (m p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p % 4 = 3) (hq : q % 4 = 3) (hc : (p : ZMod m) * q = 1)
    {n : ℕ} (h : HasMH m (n+1)) (hn : (n : ZMod m) = q) : HasMH m (n+p*q) := by
  have cp := HadamardCharacterBlock.character_spec (ZMod p) (ZMod m)
    (by rw [ZMod.ringChar_zmod_n]; omega) (by simpa using hp)
  have cq := HadamardCharacterBlock.character_spec (ZMod q) (ZMod m)
    (by rw [ZMod.ringChar_zmod_n]; omega) (by simpa using hq)
  simpa using character_step cp cq (by simpa using hc) h (by simpa using hn)

/-- The signed square of an integral seed gives an increment of `t²-1`
when its order `t` is minus one and the input order is one modulo `m`. -/
theorem regular_square_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℤ) (hs : ∀ i j, H i j = 1 ∨ H i j = -1)
    (hg : ∀ i j, ∑ t, H i t * H j t = if i=j then (Fintype.card ι : ℤ) else 0)
    (hm : (Fintype.card ι : ZMod m) = -1)
    {n : ℕ} (h : HasMH m (n+1)) (hn : (n : ZMod m) = 0) :
    HasMH m (n + (Fintype.card ι)^2) := by
  obtain ⟨B,hB,hrow,hpair,hcard⟩ := HadamardRegularSquare.extension_block m H hs hg hm
  simpa [pow_two] using extend_sign h B hB hrow (fun i j hij => by simpa [hn] using hpair i j hij) hcard

#print axioms hasMH_iff_integer
#print axioms extend_sign
#print axioms prime_character_step
#print axioms regular_square_step

end HadamardModular
