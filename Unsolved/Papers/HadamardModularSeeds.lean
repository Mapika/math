import Unsolved.Papers.HadamardModularExtension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Elementary seeds and the determinant obstruction

Kuperberg, *Hadamard matrices modulo p and small modular Hadamard matrices*,
Lemmas 2.2 and 2.3. Tensor products multiply the orders, and at an odd order
the Gram determinant forces the residue to be a square modulo a prime.
The Paley type-I seed is reduced from an integral matrix.
-/

namespace HadamardModular
open scoped BigOperators
variable {m : ℕ}

theorem base_zero (n : ℕ) (hn : (n : ZMod m) = 0) : HasMH m n :=
  ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, fun _ _ _ => by simp [hn]⟩

theorem base_four (n : ℕ) (hn : (n : ZMod m) = 4) : HasMH m n := by
  let H : Matrix (Fin n) (Fin n) (ZMod m) := fun i t => if t = i then -1 else 1
  refine ⟨H, fun i t => ?_, ?_⟩
  · by_cases he : t = i <;> simp [H, he]
  · intro i j hij
    have hdot (t : Fin n) : H i t * H j t =
        1 - (if t = i then 2 else 0) - (if t = j then 2 else 0) := by
      by_cases hi : t = i <;> by_cases hj : t = j <;>
        first | exact (hij (hi.symm.trans hj)).elim | norm_num [H, hi, hj, hij, hij.symm]
    simp_rw [hdot, Finset.sum_sub_distrib]
    simp [hn]
    ring

theorem tensor {n k : ℕ} (ha : HasMH m n) (hb : HasMH m k) : HasMH m (n*k) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  let H : Matrix (Fin n × Fin k) (Fin n × Fin k) (ZMod m) :=
    fun i j => A i.1 j.1 * B i.2 j.2
  have h : IsMH H := by
    constructor
    · intro i j
      rcases hA.sign i.1 j.1 with h | h <;> rcases hB.sign i.2 j.2 with e | e <;> simp [H,h,e]
    · rintro ⟨i,j⟩ ⟨a,b⟩ hij
      simp only [H,Fintype.sum_prod_type]
      have term (u : Fin n) (v : Fin k) :
          A i u * B j v * (A a u * B b v) = (A i u*A a u)*(B j v*B b v) := by ring
      simp only [term,← Finset.mul_sum,← Finset.sum_mul]
      by_cases he : i=a
      · have hj : j≠b := fun h => hij (Prod.ext he h)
        rw [hB.orthogonal j b hj,mul_zero]
      · rw [hA.orthogonal i a he,zero_mul]
  simpa using hasMH_of_fintype h

theorem paley (q : ℕ) [Fact q.Prime] (hq : q % 4 = 3) : HasMH m (q+1) := by
  let H := HadamardRegularSquare.paleyMatrix (ZMod q)
  have hg := HadamardRegularSquare.paleyMatrix_gram (ZMod q)
    (by rw [ZMod.ringChar_zmod_n]; omega) (by simpa using hq)
  have h : IsMH (fun i j => (H i j : ZMod m)) := by
    constructor
    · intro i j
      rcases HadamardRegularSquare.paleyMatrix_sign (ZMod q) i j with hs | hs
      · left; simp [H,hs]
      · right; simp [H,hs]
    · intro i j hij
      simp only [H,← Int.cast_mul,← Int.cast_sum,hg,if_neg hij,Int.cast_zero]
  simpa using hasMH_of_fintype h

/-- At odd orders the determinant identity makes the order a square in the
prime field, including when the order is zero in that field. -/
theorem square_of_odd {p n : ℕ} [Fact p.Prime] (h : HasMH p n) (hodd : Odd n) :
    IsSquare (n : ZMod p) := by
  obtain ⟨H,hH⟩ := h
  have gr : H*H.transpose = (n : ZMod p) • (1 : Matrix (Fin n) (Fin n) (ZMod p)) := by
    ext i j
    by_cases he : i=j <;> simpa [Matrix.mul_apply,Matrix.one_apply,he] using hH.gram i j
  have det : H.det*H.det=(n:ZMod p)^n := by
    simpa [Matrix.det_mul,Matrix.det_transpose,Matrix.det_smul] using congrArg Matrix.det gr
  by_cases hz : (n:ZMod p)=0
  · rw [hz]; exact ⟨0, by ring⟩
  obtain ⟨k,hk⟩ := hodd
  refine ⟨H.det / (n:ZMod p)^k, ?_⟩
  have e : H.det * H.det = (n:ZMod p)^k * (n:ZMod p)^k * n := by
    calc
      _ = (n:ZMod p)^n := det
      _ = _ := by nth_rw 2 [hk]; rw [show 2*k+1 = k+k+1 by omega,pow_succ,pow_add]
  field_simp
  linear_combination -e

#print axioms tensor
#print axioms square_of_odd

end HadamardModular
