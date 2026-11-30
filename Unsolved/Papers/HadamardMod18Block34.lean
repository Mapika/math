import Unsolved.Papers.HadamardMod18Order34
import Mathlib.Data.Matrix.Mul

/-!
STATUS: PARTIAL

# Integral obstruction to the two Gram forms at order 34

Apply the transpose to a parity-class indicator. Each nonzero constant of
the resulting vector belongs to a column group of the same size. Its squared
norm then either gives an integral square, or two groups of size 17 and an
integral representation of 322 as a sum of two squares. This gives a
determinant-free version of the argument in the order-34 research note.
-/

namespace HadamardMod18Block34
open Matrix
open scoped BigOperators Matrix

private abbrev Index := Fin 34
private def flag (f : Index → Bool) (b : Bool) (i : Index) : ℤ := if f i=b then 1 else 0
private def size (f : Index → Bool) (b : Bool) : ℤ := ∑ i,flag f b i
private def groupSum (f : Index → Bool) (b : Bool) (x : Index → ℤ) := ∑ i,flag f b i*x i

private theorem size_nonneg (f : Index → Bool) (b : Bool) : 0≤size f b :=
  Finset.sum_nonneg fun i _ => by simp [flag]; split <;> decide

private theorem sizes (f : Index → Bool) : size f false+size f true=34 := by
  have h (i) : flag f false i+flag f true i=1 := by cases e : f i <;> simp [flag,e]
  simp [size,← Finset.sum_add_distrib,h]

private theorem sum_by_group (f : Index → Bool) (a : Bool → ℤ) :
    ∑ i,a (f i)=size f false*a false+size f true*a true := by
  have h (i) : a (f i)=flag f false i*a false+flag f true i*a true := by
    cases e : f i <;> simp [flag,e]
  simp only [h,Finset.sum_add_distrib,← Finset.sum_mul,size]

private theorem multiply {M : Matrix Index Index ℤ} {f : Index → Bool}
    (h : ∀ i j,M i j=(if i=j then 16 else 0)+(if f i=f j then 18 else 0))
    (x : Index → ℤ) (i : Index) : (M *ᵥ x) i=16*x i+18*groupSum f (f i) x := by
  have term (j) : M i j*x j=(if i=j then 16*x i else 0)+18*(flag f (f i) j*x j) := by
    rw [h]
    by_cases e : i=j <;> by_cases a : f i=f j <;> simp_all [flag,eq_comm]
    ring
  simp only [mulVec,dotProduct,term,Finset.sum_add_distrib,← Finset.mul_sum,groupSum]
  simp

private theorem class_dot (f : Index → Bool) (b c : Bool) :
    groupSum f b (flag f c)=if b=c then size f c else 0 := by
  have h (i) : flag f b i*flag f c i = if b=c then flag f c i else 0 := by
    cases b <;> cases c <;> cases e : f i <;> simp [flag,e]
  simp [groupSum,h,Finset.sum_ite_irrel,size]

private theorem square_sizes {k x : ℤ} (hk : 0<k) (hb : k≤34) (eq : x^2=16+18*k) :
    k=10 ∨ k=26 := by
  have hx : -26≤x ∧ x≤26 := by constructor <;> nlinarith
  obtain ⟨hl,hu⟩ := hx
  interval_cases x <;> norm_num at eq <;> omega

private theorem group_size {H : Matrix Index Index ℤ} {row col : Index → Bool}
    (hr : ∀ i j,(H*H.transpose) i j=(if i=j then 16 else 0)+(if row i=row j then 18 else 0))
    (hc : ∀ i j,(H.transpose*H) i j=(if i=j then 16 else 0)+(if col i=col j then 18 else 0))
    (b : Bool) : size row b=0 ∨ size row b=10 ∨ size row b=26 := by
  classical
  let k := size row b
  let L := 16+18*k
  let u := flag row b
  let z := H.transpose *ᵥ u
  by_cases hk : k=0
  · exact Or.inl hk
  have hpos : 0<k := lt_of_le_of_ne (size_nonneg row b) (Ne.symm hk)
  have bound : k≤34 := by
    dsimp [k]; have e := sizes row
    cases b <;> linarith [size_nonneg row false,size_nonneg row true]
  have eig : (H*H.transpose) *ᵥ u=L • u := by
    funext i
    rw [multiply hr,class_dot]
    by_cases e : row i=b <;> simp [k,L,u,flag,e,Pi.smul_apply]
  have ez : (H.transpose*H) *ᵥ z=L • z := by
    calc
      _ = H.transpose *ᵥ ((H*H.transpose) *ᵥ u) := by
        unfold z; rw [mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc]
      _ = _ := by rw [eig,mulVec_smul]
  have coordinate (i) : k*z i=groupSum col (col i) z := by
    have e := congrFun ez i
    rw [multiply hc] at e
    change _ = (16+18*k)*z i at e
    linarith only [e]
  have same {i j} (e : col i=col j) : z i=z j := by
    have a := coordinate i
    rw [e,← coordinate j] at a
    exact mul_left_cancel₀ hk a
  let v (c : Bool) := if h : ∃ i,col i=c then z h.choose else 0
  have constant (i) : z i=v (col i) := by
    have ex : ∃ j,col j=col i := ⟨i,rfl⟩
    simpa only [v,dif_pos ex] using same ex.choose_spec.symm
  have classSum (c : Bool) : groupSum col c z=size col c*v c := by
    have term (i) : flag col c i*z i=flag col c i*v c := by
      by_cases e : col i=c
      · rw [constant i,e]
      · simp [flag,e]
    simp only [groupSum,term,← Finset.sum_mul,size]
  have matchSize (c : Bool) (hv : v c≠0) : size col c=k := by
    by_cases ex : ∃ i,col i=c
    · obtain ⟨i,hi⟩ := ex
      have e := coordinate i
      rw [constant i,hi,classSum] at e
      exact (mul_right_cancel₀ hv e).symm
    · exact (hv (by simp [v,ex])).elim
  have weight (c : Bool) : size col c*(v c)^2=k*(v c)^2 := by
    by_cases e : v c=0
    · simp [e]
    · rw [matchSize c e]
  have norm : z ⬝ᵥ z = k*L := by
    calc
      _ = u ⬝ᵥ (H *ᵥ z) := dotProduct_transpose_mulVec H z u
      _ = u ⬝ᵥ (L • u) := by rw [show H *ᵥ z=(H*H.transpose) *ᵥ u from mulVec_mulVec ..,eig]
      _ = k*L := by
        have term (i) : u i*(L • u) i=u i*L := by by_cases e : row i=b <;> simp [u,flag,e]
        simp only [dotProduct,term,← Finset.sum_mul,k,u,size]
  have znorm : z ⬝ᵥ z=size col false*(v false)^2+size col true*(v true)^2 := by
    simp only [dotProduct,constant,pow_two]
    exact sum_by_group col (fun c => v c*v c)
  rw [znorm,weight,weight,← mul_add] at norm
  have squares := mul_left_cancel₀ hk norm
  change (v false)^2+(v true)^2=16+18*k at squares
  right
  by_cases h0 : v false=0
  · exact square_sizes hpos bound (by simpa [h0] using squares)
  by_cases h1 : v true=0
  · exact square_sizes hpos bound (by simpa [h1] using squares)
  have e := sizes col
  rw [matchSize false h0,matchSize true h1] at e
  have bad := HadamardMod18Order34.not_sum_two_squares (v false) (v true)
  omega

/-- No integral matrix has both simultaneously oriented order-34 Gram forms. -/
theorem no_matrix (H : Matrix (Fin 34) (Fin 34) ℤ) (row col : Fin 34 → Bool)
    (hr : ∀ i j,(H*H.transpose) i j=(if i=j then 16 else 0)+(if row i=row j then 18 else 0))
    (hc : ∀ i j,(H.transpose*H) i j=(if i=j then 16 else 0)+(if col i=col j then 18 else 0)) :
    False := by
  have a := group_size hr hc false
  have b := group_size hr hc true
  have h := sizes row
  omega

#print axioms no_matrix
end HadamardMod18Block34
