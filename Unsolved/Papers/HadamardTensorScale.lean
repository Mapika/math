import Unsolved.Papers.HadamardModularSeeds

/-!
# Scaling the modulus with an ordinary Hadamard tensor factor

The row Gram factors over the product index. On a diagonal of the ordinary
factor the extra multiplier is its order. This includes the doubling map
of Eliahou and Kervaire, §2.1, used in the modulus-128 corollary
(https://morfismos.cinvestav.mx/sites/default/files/Upload/vol07-n2-2.pdf).
-/

namespace HadamardModular
open scoped BigOperators

/-- Tensoring with an ordinary order-k matrix multiplies the modulus by k. -/
theorem tensor_scale {k n m : ℕ} (ordinary : HasMH 0 k) (modular : HasMH m n) :
    HasMH (k*m) (k*n) := by
  obtain ⟨B,hBs,hBg⟩ := (hasMH_iff_integer 0 k).mp ordinary
  obtain ⟨A,hs,hg⟩ := (hasMH_iff_integer m n).mp modular
  let M : Matrix (Fin k × Fin n) (Fin k × Fin n) (ZMod (k*m)) :=
    fun i j => (((B i.1 j.1 : ℤ) * A i.2 j.2 : ℤ) : ZMod (k*m))
  have hM : IsMH M := by
    constructor
    · intro i j
      rcases hBs i.1 j.1 with h|h <;> rcases hs i.2 j.2 with e|e <;>
        simp [M,h,e]
    · rintro ⟨i,j⟩ ⟨r,s⟩ hne
      have factor : ∑ t, M (i,j) t * M (r,s) t =
          (((∑ t, B i t * B r t : ℤ) * (∑ t, A j t * A s t) : ℤ) : ZMod (k*m)) := by
        simp only [M,Fintype.sum_prod_type]
        push_cast
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring
      rw [factor]
      have bg : (∑ t, B i t * B r t) = (if i=r then (k : ℤ) else 0) := by
        simpa [Matrix.mul_apply, Int.ModEq] using hBg i r
      by_cases hir : i=r
      · have hjs : j≠s := fun h => hne (Prod.ext hir h)
        have bdiag : (∑ t, B i t*B r t : ℤ) = k := by simpa only [if_pos hir] using bg
        have adiv : (m : ℤ) ∣ ∑ t, A j t*A s t := Int.modEq_zero_iff_dvd.mp
          (by simpa [Matrix.mul_apply,hjs] using hg j s)
        rw [bdiag]
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        simpa only [Nat.cast_mul] using mul_dvd_mul_left (k:ℤ) adiv
      · have bz : (∑ t, B i t*B r t : ℤ) = 0 := by simpa only [if_neg hir] using bg
        simp [bz]
  simpa using hasMH_of_fintype hM

/-- The classical doubling step iterated along a power of two. -/
theorem binary_lift {m n : ℕ} (h : HasMH m n) (r : ℕ) :
    HasMH (2^r*m) (2^r*n) := by
  have h2 : HasMH 0 2 := by
    let A : Matrix (Fin 2) (Fin 2) (ZMod 0) := !![1,1;1,-1]
    refine ⟨A, ?_, by decide +kernel⟩
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl
  induction r with
  | zero => simpa using h
  | succ r ih => simpa only [pow_succ', Nat.mul_assoc] using tensor_scale h2 ih

#print axioms tensor_scale
#print axioms binary_lift
end HadamardModular
