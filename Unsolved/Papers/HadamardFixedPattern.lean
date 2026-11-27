import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
Every sufficiently large ordinary Hadamard matrix contains each fixed
square sign pattern. Frankl, Rödl and Wilson (1988), Theorem 1.4, give a
stronger asymptotic count. Here a second-moment row selection gives an
explicit threshold for embeddings.
-/

open Finset Matrix
namespace HadamardFixedPattern

/-- A sufficient order for the chosen pattern size. -/
def threshold (s : ℕ) := (s+1)*4^(s+1)+s+1

private def score {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n))
    (i : Fin n) : ℤ := ∑ j ∈ S, H i j

private def bad {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) :=
  univ.filter fun i => (S.card : ℤ)^2 < 4*(score H S i)^2

private theorem energy {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (gram : Hᵀ * H = (n:ℤ) • 1) (S : Finset (Fin n)) :
    ∑ i, (score H S i)^2 = (n:ℤ)*S.card := by
  classical
  let v (j : Fin n) : ℤ := if j ∈ S then 1 else 0
  have hv (i) : (H *ᵥ v) i = score H S i := by
    simp [mulVec, dotProduct, v, score, mul_ite]
  have h := H.dotProduct_transpose_mulVec v (H *ᵥ v)
  rw [mulVec_mulVec, gram, smul_mulVec, one_mulVec] at h
  have vv : v ⬝ᵥ ((n:ℤ) • v) = (n:ℤ)*S.card := by
    simp [dotProduct, v, mul_ite, mul_comm]
  rw [vv] at h
  simpa only [dotProduct, hv, pow_two] using h.symm

private theorem bad_bound {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (gram : Hᵀ * H = (n:ℤ) • 1) (S : Finset (Fin n)) {q : ℕ}
    (hs : 0 < S.card) (hq : n ≤ q*S.card) : (bad H S).card ≤ 4*q := by
  classical
  let B := bad H S
  have le : ∑ i ∈ B, (S.card:ℤ)^2 ≤ ∑ i ∈ B, 4*(score H S i)^2 := by
    exact sum_le_sum fun i hi => ((mem_filter.mp hi).2).le
  have full : ∑ i ∈ B, 4*(score H S i)^2 ≤ ∑ i, 4*(score H S i)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => by positivity)
  have h := le.trans full
  rw [← mul_sum, energy H gram] at h
  simp only [sum_const, nsmul_eq_mul] at h
  have bound : (B.card * S.card)*S.card ≤ (4*q*S.card)*S.card := by
    have hnat : B.card * S.card^2 ≤ 4*(n*S.card) := by exact_mod_cast h
    calc
      (B.card*S.card)*S.card = B.card*S.card^2 := by ring
      _ ≤ 4*(n*S.card) := hnat
      _ ≤ 4*((q*S.card)*S.card) := by gcongr
      _ = (4*q*S.card)*S.card := by ring
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right bound hs) hs

private theorem keeps_quarter {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : ∀ i j, H i j = 1 ∨ H i j = -1) (S : Finset (Fin n)) (i : Fin n)
    (hi : i ∉ bad H S) (a : ℤ) (ha : a=1 ∨ a= -1) :
    S.card ≤ 4*(S.filter fun j => H i j=a).card := by
  classical
  let K := (S.filter fun j => H i j=a).card
  have point (j : Fin n) : a * H i j = (if H i j=a then 2 else 0)-1 := by
    rcases ha with rfl|rfl <;> rcases hH i j with h|h <;> norm_num [h]
  have count : a * score H S i = 2*(K:ℤ)-S.card := by
    simp [score, mul_sum, point, sum_sub_distrib, sum_ite, K, mul_comm]
  have square : 4*(score H S i)^2 ≤ (S.card:ℤ)^2 := by simpa [bad] using hi
  by_contra! h
  have hn : (4:ℤ)*K < S.card := by exact_mod_cast h
  have strict : (S.card:ℤ)^2 < (-2*(a*score H S i))^2 := by
    apply sq_lt_sq' <;> omega
  rcases ha with rfl | rfl <;> nlinarith

private theorem select {n s : ℕ}
    (H : Matrix (Fin n) (Fin n) ℤ) (C : Matrix (Fin s) (Fin s) ℤ)
    (hH : ∀ i j, H i j = 1 ∨ H i j = -1) (hC : ∀ i j, C i j = 1 ∨ C i j = -1)
    (gram : Hᵀ * H = (n:ℤ) • 1) (large : threshold s ≤ n)
    (t : ℕ) (ht : t ≤ s) :
    ∃ (r : Fin t ↪ Fin n) (S : Fin s → Finset (Fin n)),
      (∀ j, n ≤ 4^t * (S j).card) ∧
        ∀ j k, k ∈ S j → ∀ i, H (r i) k = C (i.castLE ht) j := by
  classical
  induction t with
  | zero =>
    exact ⟨Function.Embedding.ofIsEmpty, fun _ => univ, by simp,
      fun _ _ _ i => Fin.elim0 i⟩
  | succ t ih =>
    have hts : t ≤ s := by omega
    obtain ⟨r,S,size,agrees⟩ := ih hts
    let prev := univ.image r
    let rejects := univ.biUnion fun j => bad H (S j)
    have pos : 0 < n := by unfold threshold at large; omega
    have num_bad : rejects.card ≤ s * (4*4^t) := by
      have each (j : Fin s) : (bad H (S j)).card ≤ 4*4^t := by
        apply bad_bound H gram _ _ (size j)
        by_contra! hn
        have := size j
        simp [Nat.eq_zero_of_le_zero hn] at this
        omega
      simpa [rejects] using (Finset.card_biUnion_le_card_mul (univ : Finset (Fin s))
        (fun j => bad H (S j)) (4*4^t) (fun j _ => each j))
    have less : (prev ∪ rejects).card < (univ : Finset (Fin n)).card := by
      have hp : prev.card ≤ t := by simpa [prev] using (card_image_le (s := univ) (f := r))
      have hpw : 4*4^t ≤ 4^(s+1) := by
        rw [mul_comm, ← pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have step := Nat.mul_le_mul_left s hpw
      have total := Finset.card_union_le prev rejects
      simp only [card_univ, Fintype.card_fin]
      unfold threshold at large
      rw [Nat.add_mul, one_mul] at large
      omega
    obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card less
    have outside : a ∉ Set.range r := by
      rintro ⟨k,rfl⟩
      exact ha (mem_union_left _ (mem_image.mpr ⟨k, mem_univ _, rfl⟩))
    have good (j : Fin s) : a ∉ bad H (S j) := fun h =>
      ha (mem_union_right prev (mem_biUnion.mpr ⟨j, mem_univ _, h⟩))
    let idx : Fin s := ⟨t, by omega⟩
    let S' (j : Fin s) := (S j).filter fun k => H a k = C idx j
    refine ⟨Fin.Embedding.snoc r outside, S', ?_, ?_⟩
    · intro j
      have keep := keeps_quarter H hH (S j) a (good j) (C idx j) (hC idx j)
      calc
        n ≤ 4^t * (S j).card := size j
        _ ≤ 4^t * (4*(S' j).card) := Nat.mul_le_mul_left _ keep
        _ = 4^(t+1)*(S' j).card := by rw [pow_succ, mul_assoc]
    · intro j k hk i
      obtain ⟨hkold, hknew⟩ := mem_filter.mp hk
      refine Fin.lastCases ?_ (fun a' => ?_) i
      · rw [Fin.Embedding.snoc_last]
        exact hknew
      · rw [Fin.Embedding.snoc_castSucc]
        exact agrees _ _ hkold a'

/-- Every prescribed square sign pattern occurs, with distinct rows and
distinct columns, in each ordinary Hadamard matrix of sufficiently large order. -/
theorem embeds {n s : ℕ}
    (H : Matrix (Fin n) (Fin n) ℤ) (C : Matrix (Fin s) (Fin s) ℤ)
    (hH : ∀ i j, H i j = 1 ∨ H i j = -1) (hC : ∀ i j, C i j = 1 ∨ C i j = -1)
    (gram : Hᵀ * H = (n:ℤ) • 1) (large : threshold s ≤ n) :
    ∃ r c : Fin s ↪ Fin n, ∀ i j, H (r i) (c j) = C i j := by
  classical
  obtain ⟨r,S,size,agrees⟩ := select H C hH hC gram large s le_rfl
  have enough (j : Fin s) : s ≤ (S j).card := by
    have h := size j
    have lower : 4^s*s ≤ n := by
      unfold threshold at large
      rw [pow_succ] at large
      nlinarith
    exact Nat.le_of_mul_le_mul_left (lower.trans h) (by positivity)
  have hall (T : Finset (Fin s)) : T.card ≤ (T.biUnion S).card := by
    rcases T.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · simp
    · have h := card_le_card (show S j ⊆ T.biUnion S from fun k hk => mem_biUnion.mpr ⟨j,hj,hk⟩)
      have ht : T.card ≤ s := by simpa using T.card_le_univ
      exact ht.trans ((enough j).trans h)
  obtain ⟨c,hc,cm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' S).mp hall
  exact ⟨r,⟨c,hc⟩,fun i j => agrees _ _ (cm j) i⟩

/-- The row-Gram version follows by transposing the matrices and
interchanging the row and column embeddings. -/
theorem embeds_of_row_gram {n s : ℕ}
    (H : Matrix (Fin n) (Fin n) ℤ) (C : Matrix (Fin s) (Fin s) ℤ)
    (hH : ∀ i j, H i j = 1 ∨ H i j = -1) (hC : ∀ i j, C i j = 1 ∨ C i j = -1)
    (gram : H * Hᵀ = (n:ℤ) • 1) (large : threshold s ≤ n) :
    ∃ r c : Fin s ↪ Fin n, ∀ i j, H (r i) (c j) = C i j := by
  obtain ⟨r,c,h⟩ := embeds Hᵀ Cᵀ (fun i j => hH j i) (fun i j => hC j i)
    (by simpa using gram) large
  exact ⟨c,r,fun i j => h j i⟩

#print axioms embeds
#print axioms embeds_of_row_gram
end HadamardFixedPattern
