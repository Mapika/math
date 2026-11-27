import Unsolved.Papers.HadamardModularExtension

/-!
# The half-product of two ordinary real Hadamard matrices

Agayan's multiplication theorem sends orders 4a and 4b to order 8ab.
Pair the first matrix's columns and the second matrix's rows. Within
each column pair, the relative sign chooses which second row to use.
See Craigen, Seberry and Zhang, Product of four Hadamard matrices.
-/

namespace HadamardHalfProduct
open HadamardModular
open scoped BigOperators

private def choice (x y : ℤ) : Bool := decide (x≠y)

private theorem pair_dot (x y z w : ℤ) (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1)
    (hz : z=1 ∨ z= -1) (hw : w=1 ∨ w= -1) :
    2*(if choice x y=choice z w then x*z else 0) = x*z+y*w := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    rcases hz with rfl|rfl <;> rcases hw with rfl|rfl <;> decide

theorem half_product {a b : ℕ} (HA : HasMH 0 (2*a)) (HB : HasMH 0 (2*b)) :
    HasMH 0 ((2*a)*b) := by
  classical
  obtain ⟨A,sa,ga⟩ := (hasMH_iff_integer ..).mp HA
  obtain ⟨B,sb,gb⟩ := (hasMH_iff_integer ..).mp HB
  let ea : Bool × Fin a ≃ Fin (2*a) := Fintype.equivFinOfCardEq (by simp)
  let eb : Bool × Fin b ≃ Fin (2*b) := Fintype.equivFinOfCardEq (by simp)
  let X (i : Fin (2*a)) (c : Bool) (k : Fin a) : ℤ := A i (ea (c,k))
  let color (i : Fin (2*a)) (k : Fin a) := choice (X i false k) (X i true k)
  let R := Fin (2*a) × Fin b
  let K := Fin a × Fin (2*b)
  let e : R ≃ K := Fintype.equivOfCardEq (by simp only [R,K,Fintype.card_prod,Fintype.card_fin]; ring)
  let entry (r : R) (t : K) : ℤ := X r.1 false t.1 * B (eb (color r.1 t.1,r.2)) t.2
  let H : Matrix R R (ZMod 0) := fun i j => entry i (e j)
  have signX (i c j) : X i c j=1 ∨ X i c j= -1 := sa _ _
  have good : IsMH H := by
    constructor
    · intro i j
      change X i.1 false (e j).1 * (B _ _ : ℤ)=1 ∨ X i.1 false (e j).1 * (B _ _ : ℤ)= -1
      have bs : B (eb (color i.1 (e j).1,i.2)) (e j).2=1 ∨ B (eb (color i.1 (e j).1,i.2)) (e j).2= -1 := sb _ _
      rcases signX i.1 false (e j).1 with h|h <;> rcases bs with v|v <;>
        simp only [h,v] <;> norm_num
    · rintro ⟨i,u⟩ ⟨j,v⟩ ne
      change (∑ t : R,entry (i,u) (e t)*entry (j,v) (e t))=0
      rw [e.sum_comp (fun t => entry (i,u) t*entry (j,v) t),Fintype.sum_prod_type]
      have block (k : Fin a) :
          (∑ t : Fin (2*b),entry (i,u) (k,t)*entry (j,v) (k,t)) =
            (if color i k=color j k ∧ u=v then X i false k*X j false k else 0)*(2*b:ℕ) := by
        have factor (t : Fin (2*b)) : entry (i,u) (k,t)*entry (j,v) (k,t) =
            (X i false k*X j false k)*
              (B (eb (color i k,u)) t * B (eb (color j k,v)) t) := by dsimp [entry]; ring
        simp only [factor,← Finset.mul_sum]
        have gram_int (x y : Fin (2*b)) : (∑ t,B x t*B y t)=
            if x=y then ((2*b:ℕ):ℤ) else 0 := by
          simpa [Matrix.mul_apply] using gb x y
        rw [gram_int]
        simp only [EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq]
        split_ifs <;> simp
      simp_rw [block]
      by_cases eq : u=v
      · subst v
        have ij : i≠j := fun h => ne (Prod.ext h rfl)
        have gram : (∑ t,A i t*A j t)=0 := by simpa [Matrix.mul_apply,ij] using ga i j
        have split : (∑ k : Fin a, (X i false k*X j false k + X i true k*X j true k))=0 := by
          have rearr := ea.sum_comp (fun t => (A i t : ℤ)*A j t)
          rw [Fintype.sum_prod_type,Fintype.sum_bool] at rearr
          rw [Finset.sum_add_distrib,add_comm]; exact rearr.trans gram
        have hh (k : Fin a) := pair_dot (X i false k) (X i true k) (X j false k) (X j true k)
          (signX ..) (signX ..) (signX ..) (signX ..)
        simp only [and_true,← Finset.sum_mul]
        suffices zero : (∑ k : Fin a, if color i k=color j k then X i false k*X j false k else 0)=0 by
          rw [zero,zero_mul]
        have twice := congrArg (fun f : Fin a → ℤ => ∑ k,f k) (funext hh)
        change (∑ k : Fin a,2*(if color i k=color j k then X i false k*X j false k else 0))=_ at twice
        rw [← Finset.mul_sum,split] at twice
        omega
      · simp [eq]
  simpa [R] using hasMH_of_fintype good

#print axioms half_product
end HadamardHalfProduct
