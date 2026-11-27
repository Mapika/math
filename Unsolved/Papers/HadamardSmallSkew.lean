import Unsolved.Papers.HadamardMaskCheck
import Unsolved.Papers.HadamardRealCoreExtension

/-!
# Ordinary skew Hadamard matrices through order 128

The finite words come from the good-matrix construction implemented in
SageMath's `skew_hadamard_matrix_from_good_matrices_smallcases`, which
credits its tables to G. Szekeres (1988).
https://doc.sagemath.org/html/en/reference/combinat/sage/combinat/matrices/hadamard_matrix.html

We check the four cyclic autocorrelations over the integers, the skewness of
the first word, and use ordinary skew doubling for the remaining orders.
-/

namespace HadamardSmallSkew

open HadamardGoethalsSeidel HadamardRealCoreExtension
open scoped BigOperators

private theorem array_diag_block {ι : Type*} [AddCommGroup ι] (f : Fin 4 → ι → ZMod 0)
    (i : Fin 4) (x y : ι) : array f (i,x) (i,y) = f 0 (y-x) := by
  fin_cases i <;> change f 0 (y + -x) = f 0 (y-x) <;> rw [sub_eq_add_neg]

private theorem array_skew_blocks {ι : Type*} [AddCommGroup ι] (f : Fin 4 → ι → ZMod 0)
    (i j : Fin 4) (hij : i ≠ j) (x y : ι) :
    array f (i,x) (j,y) + array f (j,y) (i,x) = 0 := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals first
    | change f _ (-x-y) + -f _ (-y-x) = 0; rw [show -x-y = -y-x by abel]; simp
    | change -f _ (-x-y) + f _ (-y-x) = 0; rw [show -x-y = -y-x by abel]; simp
    | change f _ (y+x) + -f _ (x+y) = 0; rw [add_comm x y]; simp
    | change -f _ (y+x) + f _ (x+y) = 0; rw [add_comm x y]; simp

private theorem skew_of_words {n : ℕ} [NeZero n] (masks : Fin 4 → ℕ)
    (hf : ∀ s : Fin n, s ≠ 0 → ∑ k, HadamardMaskCheck.autocorr n (masks k) s.val = 0)
    (h0 : (masks 0).testBit 0 = false)
    (ha : ∀ s : Fin n, s ≠ 0 → (masks 0).testBit (-s).val = !(masks 0).testBit s.val) :
    HasSkewHadamard (4*n) := by
  let f : Fin 4 → Fin n → ZMod 0 := fun i => maskWord (masks i)
  suffices h : IsSkewHadamard (array f) by simpa using of_fintype h
  constructor
  · apply array_sign
    intro k s
    cases he : (masks k).testBit s.val <;> simp [f,maskWord,he]
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    apply (array_gram f i j x y).trans
    split_ifs with e
    · subst j
      have hxy : x-y ≠ 0 := fun he => h (by rw [sub_eq_zero.mp he])
      have hsum := hf (x-y) hxy
      simp only [f, HadamardMaskCheck.corr_eq_score, ← Int.cast_sum]
      change (↑(∑ k, HadamardMaskCheck.autocorr n (masks k) (x-y).val) : ZMod 0) = 0
      rw [hsum]
    · rfl
  · rintro ⟨i,x⟩
    rw [array_diag_block,sub_self]
    simp [f,maskWord,h0]
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    by_cases e : i = j
    · subst j
      rw [array_diag_block,array_diag_block]
      have hxy : y-x ≠ 0 := fun he => h (by rw [sub_eq_zero.mp he])
      have hneg := ha (y-x) hxy
      rw [neg_sub] at hneg
      cases he : (masks 0).testBit (y-x).val <;>
        simp [he] at hneg <;> simp [f,maskWord,he,hneg]
    · exact array_skew_blocks f i j e x y

/-- Four negative-position masks for each odd word length through 31. -/
private def goodMasks : Fin 16 → Fin 4 → ℕ :=
  ![![0, 0, 0, 0],
    ![4, 6, 6, 0],
    ![24, 18, 30, 30],
    ![104, 24, 36, 66],
    ![464, 180, 462, 72],
    ![1332, 240, 1122, 1902],
    ![5236, 7182, 2868, 7902],
    ![31936, 19506, 31326, 23994],
    ![79180, 57324, 31608, 60252],
    ![134394, 134916, 386682, 435798],
    ![1308684, 397848, 1659558, 1856142],
    ![6819816, 4046268, 2942772, 6636198],
    ![17112444, 8729220, 30963822, 27491094],
    ![72569692, 14979696, 9042192, 59075100],
    ![303404524, 236139036, 197866740, 7678848],
    ![1277344716, 1269024210, 498175416, 1077259266]]

private theorem base (k : Fin 16) : HasSkewHadamard (4*(2*k.val+1)) := by
  let _ : NeZero (2*k.val+1) := ⟨by omega⟩
  apply skew_of_words (goodMasks k)
  · revert k
    decide +kernel
  · revert k
    decide +kernel
  · revert k
    decide +kernel

/-- An ordinary skew Hadamard matrix exists at every positive multiple of
four at most 128, using only explicitly verified integer matrices. -/
theorem exists_of_four_dvd (n : ℕ) (hn : 0 < n) (h4 : 4 ∣ n) (h128 : n ≤ 128) :
    HasSkewHadamard n := by
  obtain ⟨k, rfl⟩ := h4
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases he : k % 2 = 0
    · have hsmall := ih (k/2) (by omega) (by omega) (by omega)
      convert skew_double hsmall using 1
      omega
    · let i : Fin 16 := ⟨k/2, by omega⟩
      convert base i using 1
      dsimp [i]
      omega

#print axioms exists_of_four_dvd

end HadamardSmallSkew
