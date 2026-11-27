import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# A positive seven-column obstruction to nonnegative rank-two completion

The given entries are all 1 or 3. The six parameters are the missing entries.
Two fully observed coordinates in columns 1 and 2 fix a basis for any
rank-two completion. The plane they span cannot meet all the prescribed
positive pairs if the missing entries are nonnegative.
See `docs/positive-completion.md` and Kubjas and Metsälampi, Question 2
(https://acris.aalto.fi/ws/portalfiles/portal/221824919/Geometry_of_low_nonnegative_rank_matrix_completion.pdf#page=32).
-/

namespace PositiveCompletionObstruction

def completion (u v w x y z : ℝ) : Matrix (Fin 3) (Fin 7) ℝ :=
  !![1, 1, 3, 1, 3, y, z;
     1, 3, 1, w, x, 1, 3;
     1, u, v, 3, 1, 3, 1]

theorem signed_completion : (completion 2 2 5 (-1) 5 (-1)).rank ≤ 2 := by
  let L : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1/2, 1/2]
  let R : Matrix (Fin 2) (Fin 7) ℝ := !![1, 1, 3, 1, 3, 5, -1; 1, 3, 1, 5, -1, 1, 3]
  have hf : completion 2 2 5 (-1) 5 (-1) = L * R := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [completion, L, R, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hf]
  exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)

theorem nonnegative_completion_rank (u v w x y z : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (completion u v w x y z).rank = 3 := by
  let M := completion u v w x y z
  apply le_antisymm (Matrix.rank_le_card_height M)
  by_contra! small
  have det_zero (j : Fin 7) : (M.submatrix id ![1, 2, j]).det = 0 := by
    by_contra h
    have hl := M.rank_submatrix_le id ![1, 2, j]
    rw [Matrix.rank_of_det_ne_zero h] at hl
    change 3 ≤ M.rank at hl
    change M.rank < 3 at small
    exact (Nat.not_lt_of_ge hl) small
  let a := 3*v-u
  let b := 3*u-v
  have plane (j : Fin 7) : a * M 0 j + b * M 1 j = 8 * M 2 j := by
    have h := det_zero j
    rw [Matrix.det_fin_three] at h
    change 1 * 1 * M 2 j - 1 * M 1 j * v - 3 * 3 * M 2 j + 3 * M 1 j * u +
      M 0 j * 3 * v - M 0 j * 1 * u = 0 at h
    dsimp [a, b]
    linear_combination h
  have sum : a + b = 8 := by simpa [M, completion] using plane 0
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have h4 := plane 4
      have h6 := plane 6
      change a * 3 + b * x = 8 * 1 at h4
      change a * z + b * 3 = 8 * 1 at h6
      linarith [mul_nonneg hb hx, mul_nonneg ha hz]
    · have h1 := plane 1
      have h3 := plane 3
      change a * 1 + b * 3 = 8 * u at h1
      change a * 1 + b * w = 8 * 3 at h3
      linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) hw]
  · have h2 := plane 2
    have h5 := plane 5
    change a * 3 + b * 1 = 8 * v at h2
    change a * y + b * 1 = 8 * 3 at h5
    linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) hy]

#print axioms signed_completion
#print axioms nonnegative_completion_rank

end PositiveCompletionObstruction
