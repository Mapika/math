import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

/-!
# Extension of a 7-modular Hadamard matrix by a modular design

This is the normalized-core and design-sum construction of Kuperberg,
*Hadamard matrices modulo a prime*, §§3–4. The theorem `extend` accepts an
unnormalized seed and a modular incidence matrix. All inner products are
computed in ℤ/7, including the Gram diagonal of the resulting sign matrix.
-/

namespace HadamardModSeven
open scoped BigOperators

/-- A square matrix whose entries are the two sign residues. -/
def SignMatrix {ι : Type*} (H : Matrix ι ι (ZMod 7)) : Prop :=
  ∀ i j, H i j = 1 ∨ H i j = -1

/-- Pairwise orthogonality of distinct sign rows modulo seven. -/
structure IsMH {ι : Type*} [Fintype ι] (H : Matrix ι ι (ZMod 7)) : Prop where
  sign : SignMatrix H
  orthogonal : ∀ i j, i ≠ j → ∑ t, H i t * H j t = 0

/-- Existence of an order-`n` 7-modular Hadamard matrix. -/
def HasMH (n : ℕ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) (ZMod 7), IsMH H

private theorem sign_sq {a : ZMod 7} (h : a = 1 ∨ a = -1) : a * a = 1 := by
  rcases h with rfl | rfl <;> norm_num

private theorem sign_mul {a b : ZMod 7} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- Including the diagonal gives the usual modular Gram identity. -/
theorem IsMH.gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι (ZMod 7)} (h : IsMH H) (i j : ι) :
    ∑ t, H i t * H j t = if i = j then (Fintype.card ι : ZMod 7) else 0 := by
  split_ifs with hij
  · subst j
    simp [fun t => sign_sq (h.sign i t)]
  · exact h.orthogonal i j hij

/-- The residue-field definition is equivalent to the entrywise integer
definition `H Hᵀ ≡ n I (mod 7)` for a matrix of actual signs. -/
theorem hasMH_iff_integer (n : ℕ) : HasMH n ↔
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, (H * H.transpose) i j ≡ (if i = j then (n : ℤ) else 0) [ZMOD 7] := by
  classical
  constructor
  · rintro ⟨M, hM⟩
    let H : Matrix (Fin n) (Fin n) ℤ := fun i j => if M i j = 1 then 1 else -1
    have lift (i j : Fin n) : (H i j : ZMod 7) = M i j := by
      by_cases hp : M i j = 1
      · simp [H, hp]
      · simp only [H, if_neg hp, Int.cast_neg, Int.cast_one]
        exact ((hM.sign i j).resolve_left hp).symm
    refine ⟨H, fun i j => ?_, fun i j => ?_⟩
    · by_cases hp : M i j = 1 <;> simp [H, hp]
    · apply (ZMod.intCast_eq_intCast_iff _ _ 7).mp
      simpa [Matrix.mul_apply, Int.cast_ite, lift] using hM.gram i j
  · rintro ⟨H, hs, hg⟩
    refine ⟨fun i j => (H i j : ZMod 7), fun i j => ?_, ?_⟩
    · rcases hs i j with hp | hn
      · exact Or.inl (by simp [hp])
      · exact Or.inr (by simp [hn])
    · intro i j hij
      simpa [Matrix.mul_apply, hij] using
        (ZMod.intCast_eq_intCast_iff _ _ 7).mpr (hg i j)

/-- Relabel any finite square index set by its cardinal. -/
theorem hasMH_of_fintype {ι : Type*} [Fintype ι] {H : Matrix ι ι (ZMod 7)}
    (h : IsMH H) : HasMH (Fintype.card ι) := by
  classical
  let e := (Fintype.equivFin ι).symm
  refine ⟨fun i j => H (e i) (e j), fun i j => h.sign _ _, ?_⟩
  intro i j hij
  exact (e.sum_comp (fun t => H (e i) t * H (e j) t)).trans
    (h.orthogonal _ _ (fun eq => hij (e.injective eq)))

/-- Make the first row and column all ones by signed row and column multipliers. -/
theorem normalized {n : ℕ} (h : HasMH (n+1)) :
    ∃ H : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod 7),
      IsMH H ∧ (∀ j, H 0 j = 1) ∧ (∀ i, H i 0 = 1) := by
  obtain ⟨M, hM⟩ := h
  let col := fun j => M 0 j * M 0 0
  let H : Matrix _ _ (ZMod 7) := fun i j => M i 0 * M i j * col j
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

private def joined {n : ℕ} {ι : Type*} (H : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod 7))
    (S : Matrix ι ι (ZMod 7)) : Matrix (Fin n ⊕ ι) (Fin n ⊕ ι) (ZMod 7)
  | .inl i, .inl j => H i.succ j.succ
  | .inr i, .inr j => S i j
  | _, _ => 1

/-- The sign form of the construction. The lower-right block has row sum one
and off-diagonal row product equal to minus the seed's core size. -/
theorem extend_sign {n : ℕ} {ι : Type*} [Fintype ι] (h : HasMH (n+1))
    (S : Matrix ι ι (ZMod 7)) (hs : SignMatrix S)
    (hrow : ∀ i, ∑ t, S i t = 1)
    (hpair : ∀ i j, i ≠ j → ∑ t, S i t * S j t = -(n : ZMod 7))
    (hcard : (Fintype.card ι : ZMod 7) = 1) :
    HasMH (n + Fintype.card ι) := by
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
theorem extend {n : ℕ} {ι : Type*} [Fintype ι] (h : HasMH (n+1))
    (D : Matrix ι ι (ZMod 7)) (hD : ∀ i j, D i j = 0 ∨ D i j = 1)
    (hrow : ∀ i, ∑ t, D i t = 1)
    (hpair : ∀ i j, i ≠ j → 4 * (∑ t, D i t * D j t) = 4 - ((n+1 : ℕ) : ZMod 7))
    (hcard : (Fintype.card ι : ZMod 7) = 1) :
    HasMH (n + Fintype.card ι) := by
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
      _ = -(n : ZMod 7) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hrow, hcard,
          hpair i j hij, Nat.cast_add, Nat.cast_one]
        ring

#print axioms extend
#print axioms IsMH.gram
#print axioms hasMH_iff_integer

end HadamardModSeven
