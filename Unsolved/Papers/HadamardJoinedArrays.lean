import Unsolved.Papers.HadamardGoethalsSeidel

/-!
# Joining two four-block arrays over different abelian groups

This is the construction used for the small exceptional orders in the
modulus-128 problem of Egan, Kotsireas, London and Ó Catháin (§5.4).
The two groups can have different orders. A four-by-four Hadamard sign
matrix fills the rectangular blocks between their Goethals–Seidel arrays.
The conditions are two autocorrelation identities and a four-by-four
identity on the row sums.
-/

namespace HadamardJoinedArrays

open HadamardModular HadamardGoethalsSeidel
open scoped BigOperators

variable {m : ℕ} {G K : Type*}
  [Fintype G] [Fintype K] [AddCommGroup G] [AddCommGroup K]

/-- Each nonzero shift of one quadruple compensates for the other group. -/
def compensates (f : Fin 4 → G → ZMod m) (v : ℕ) : Prop :=
  ∀ s : G, s ≠ 0 → ∑ k, corr (f k) (f k) s = -4 * (v : ZMod m)

omit [AddCommGroup K] in
private theorem within (f : Fin 4 → G → ZMod m) (h : compensates f (Fintype.card K))
    (D : Matrix (Fin 4) (Fin 4) (ZMod m)) (hD : IsMH D)
    (i j : Fin 4) (x y : G) (hne : (i,x) ≠ (j,y)) :
    (∑ t, array f (i,x) t * array f (j,y) t) +
      (∑ t : Fin 4 × K, D i t.1 * D j t.1) = 0 := by
  rw [array_gram, Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  rw [hD.gram]
  by_cases e : i=j
  · subst j
    have hxy : x-y ≠ 0 := fun he => hne (by rw [sub_eq_zero.mp he])
    simp [h _ hxy]; ring
  · simp [e]

private theorem cross (f : Fin 4 → G → ZMod m) (g : Fin 4 → K → ZMod m)
    (D : Matrix (Fin 4) (Fin 4) (ZMod m))
    (h : ∀ i j, (∑ k, rowTotals (fun l => ∑ t, f l t) i k * D j k) +
       (∑ k, D i k * rowTotals (fun l => ∑ t, g l t) j k) = 0)
    (i j : Fin 4) (x : G) (y : K) :
    (∑ t : Fin 4 × G, array f (i,x) t * D j t.1) +
      (∑ t : Fin 4 × K, D i t.1 * array g (j,y) t) = 0 := by
  simp only [Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum, block_row]
  exact h i j

/-- The signed matrix has order four times the sum of the two group orders. -/
theorem construct (f : Fin 4 → G → ZMod m) (g : Fin 4 → K → ZMod m)
    (hf : ∀ k, IsSign (f k)) (hg : ∀ k, IsSign (g k))
    (cf : compensates f (Fintype.card K)) (cg : compensates g (Fintype.card G))
    (D : Matrix (Fin 4) (Fin 4) (ZMod m)) (hD : IsMH D)
    (hcross : ∀ i j, (∑ k, rowTotals (fun l => ∑ t, f l t) i k * D j k) +
        (∑ k, D i k * rowTotals (fun l => ∑ t, g l t) j k) = 0) :
    HasMH m (4*(Fintype.card G + Fintype.card K)) := by
  let H := Matrix.fromBlocks (array f) (fun i j => D i.1 j.1)
    (fun i j => D i.1 j.1) (array g)
  have ok : IsMH H := by
    constructor
    · rintro (i|i) (j|j)
      · exact array_sign f hf i j
      · exact hD.sign _ _
      · exact hD.sign _ _
      · exact array_sign g hg i j
    · rintro (⟨i,x⟩|⟨i,x⟩) (⟨j,y⟩|⟨j,y⟩) hne <;> rw [Fintype.sum_sum_type]
      · exact within f cf D hD i j x y (fun he => hne (congrArg Sum.inl he))
      · exact cross f g D hcross i j x y
      · change (∑ t : Fin 4 × G, D i t.1 * array f (j,y) t) +
              (∑ t : Fin 4 × K, array g (i,x) t * D j t.1) = 0
        simpa only [mul_comm] using cross f g D hcross j i y x
      · rw [add_comm]
        exact within g cg D hD i j x y (fun he => hne (congrArg Sum.inr he))
  simpa [Nat.mul_add] using hasMH_of_fintype ok

#print axioms construct

end HadamardJoinedArrays
