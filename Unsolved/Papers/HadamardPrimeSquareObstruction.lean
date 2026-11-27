import Unsolved.Papers.HadamardModularSeeds
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# A local rank obstruction for modular Hadamard matrices

An integral Gram matrix congruent to p times a unit scalar modulo p²
forces the row code over the prime field to have dimension half the
order. The rank and self-dual-code criteria for ordinary Hadamard and
weighing matrices are classical. Here it suffices to know the Gram
congruence.
-/

namespace HadamardPrimeSquareObstruction
open Matrix Module
open scoped BigOperators

private theorem gram_decomposition {p n c : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, (A*A.transpose) i j ≡ (if i=j then (p:ℤ)*c else 0) [ZMOD (p:ℤ)^2]) :
    ∃ E : Matrix (Fin n) (Fin n) ℤ,
      A*A.transpose = (p:ℤ) • ((c:ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) + (p:ℤ) • E) := by
  classical
  have hd (i j : Fin n) := (Int.modEq_iff_dvd.mp (h i j).symm)
  choose E hE using hd
  refine ⟨E, ?_⟩
  ext i j
  have hh := hE i j
  change (A*A.transpose) i j = (p:ℤ)*((c:ℤ)*(1 : Matrix (Fin n) (Fin n) ℤ) i j + (p:ℤ)*E i j)
  by_cases he : i=j <;> simp only [Matrix.one_apply, he, if_true, if_false, mul_one, mul_zero,
    zero_add] at hh ⊢ <;> linear_combination hh

/-- Matrices whose Gram is divisible exactly once by p in every invariant
factor have rank n/2 over the residue field. -/
theorem twice_rank {p n c : ℕ} [Fact p.Prime] (hc : ¬ p ∣ c)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, (A*A.transpose) i j ≡ (if i=j then (p:ℤ)*c else 0) [ZMOD (p:ℤ)^2]) :
    2 * (A.map (Int.castRingHom (ZMod p))).rank = n := by
  classical
  let f := Int.castRingHom (ZMod p)
  let D := A.map f
  obtain ⟨E,hE⟩ := gram_decomposition A h
  have hp0 : f (p:ℤ) = 0 := by simp [f]
  have mapped (M : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
      f ∘ (M *ᵥ v) = M.map f *ᵥ (f ∘ v) := funext (f.map_mulVec M v)
  have gram0 : D*D.transpose = 0 := by
    ext i j
    have hg := congrArg f (congrFun (congrFun hE i) j)
    simp [D, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      f, Matrix.map_apply] at hg ⊢
    exact hg
  have range_le : LinearMap.range D.transpose.mulVecLin ≤ LinearMap.ker D.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    change D *ᵥ (D.transpose *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec,gram0,Matrix.zero_mulVec]
  have ker_le : LinearMap.ker D.transpose.mulVecLin ≤ LinearMap.range D.mulVecLin := by
    intro y hy
    let Y (i : Fin n) : ℤ := (y i).val
    have hY : f ∘ Y = y := by ext i; simp [Y,f]
    have hz : f ∘ (A.transpose *ᵥ Y) = 0 := by
      rw [mapped,hY]
      exact hy
    have hd (i : Fin n) : (p:ℤ) ∣ (A.transpose *ᵥ Y) i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hz i)
    choose Z hZ using hd
    have hAZ : A.transpose *ᵥ Y = (p:ℤ) • Z := funext hZ
    have eqZ : A *ᵥ Z = (c:ℤ) • Y + (p:ℤ) • (E *ᵥ Y) := by
      have eq := congrArg (fun M => M *ᵥ Y) hE
      rw [← Matrix.mulVec_mulVec,hAZ,Matrix.mulVec_smul,Matrix.smul_mulVec,
        Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec] at eq
      ext i
      apply mul_left_cancel₀ (show (p:ℤ)≠0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      exact congrFun eq i
    have heq : D *ᵥ (f ∘ Z) = (c:ZMod p) • y := by
      rw [← mapped A Z,eqZ,← hY]
      ext i; simp [f,Function.comp_def]
    have hcy : (c:ZMod p) • y ∈ LinearMap.range D.mulVecLin := ⟨f ∘ Z,heq⟩
    have hcu : (c:ZMod p) ≠ 0 := fun e => hc ((ZMod.natCast_eq_zero_iff c p).mp e)
    simpa [smul_smul,hcu] using
      (LinearMap.range D.mulVecLin).smul_mem (c:ZMod p)⁻¹ hcy
  have h₁ := Submodule.finrank_mono range_le
  have h₂ := Submodule.finrank_mono ker_le
  have l := D.mulVecLin.finrank_range_add_finrank_ker
  have r := D.transpose.mulVecLin.finrank_range_add_finrank_ker
  have tr := Matrix.rank_transpose D
  change finrank _ (LinearMap.range D.transpose.mulVecLin) = finrank _ (LinearMap.range D.mulVecLin) at tr
  rw [finrank_fin_fun] at l r
  change 2 * finrank _ (LinearMap.range D.mulVecLin) = n
  omega

#print axioms twice_rank

/-- Select a maximal independent subfamily without changing its span. -/
private theorem independent_indices {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (v : Fin n → V) :
    ∃ s : Set (Fin n), LinearIndepOn K v s ∧
      Nat.card s = finrank K (Submodule.span K (Set.range v)) := by
  classical
  obtain ⟨s, -, -, hspan, hs⟩ := exists_linearIndepOn_extension (linearIndepOn_empty K v)
    (Set.empty_subset (Set.univ : Set (Fin n)))
  rw [Set.image_univ] at hspan
  have he := Submodule.span_eq_of_le (Submodule.span K (v '' s)) hspan
    (Submodule.span_mono (Set.image_subset_range v s))
  rw [Set.image_eq_range] at he
  refine ⟨s, hs, ?_⟩
  rw [he, finrank_span_eq_card hs.linearIndependent, Nat.card_eq_fintype_card]

/-- A self-orthogonal row space of half the ambient dimension forces
the discriminant of a split quadratic space. -/
theorem square_discriminant {K : Type*} [Field K] {n : ℕ} (D : Matrix (Fin n) (Fin n) K)
    (h : D*D.transpose = 0) (half : 2*D.rank=n) :
    IsSquare ((-1:K)^D.rank) := by
  classical
  obtain ⟨rows, hi, hrows⟩ := independent_indices (K:=K) D.row
  have hr : Fintype.card rows = D.rank := by
    rw [← Nat.card_eq_fintype_card, hrows, ← D.rank_transpose, D.transpose.rank_eq_finrank_span_cols]
    rfl
  let M : Matrix rows (Fin n) K := D.submatrix Subtype.val id
  have hM : M.rank = Fintype.card rows := by
    rw [← M.rank_transpose, M.transpose.rank_eq_finrank_span_cols]
    exact finrank_span_eq_card hi.linearIndependent
  obtain ⟨cols, hc, hcols⟩ := independent_indices (K:=K) M.col
  have hcard : Fintype.card cols = Fintype.card rows := by
    rw [← Nat.card_eq_fintype_card, hcols, ← M.rank_eq_finrank_span_cols, hM]
  let left := Fintype.equivOfCardEq hcard.symm
  have hcompl : Fintype.card {i : Fin n // i ∉ cols} = Fintype.card rows := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcard, hr]; omega
  let right := Fintype.equivOfCardEq hcompl.symm
  let P : Matrix rows rows K := M.submatrix id fun i => (left i).val
  let Q : Matrix rows rows K := M.submatrix id fun i => (right i).val
  have hP : P.det ≠ 0 := (P.isUnit_iff_isUnit_det.mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp (hc.linearIndependent.comp left left.injective))).ne_zero
  have eq : P*P.transpose + Q*Q.transpose = 0 := by
    ext i j
    let f (k : Fin n) := M i k * M j k
    change (∑ k, f (left k).val) + (∑ k, f (right k).val) = 0
    rw [left.sum_comp (fun x : cols => f x.val), right.sum_comp (fun x => f x.val),
      Fintype.sum_subtype_add_sum_subtype (· ∈ cols)]
    exact congrFun (congrFun h i.val) j.val
  have e := congrArg Matrix.det (eq_neg_of_add_eq_zero_left eq)
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_neg, hr] at e
  have hQ : Q.det ≠ 0 := by
    intro hz
    simp [hz, hP] at e
  refine ⟨P.det / Q.det, ?_⟩
  field_simp
  linear_combination -e

/-- At a prime congruent to three modulo four, divisibility of the
order exactly once by that prime forces divisibility by four. -/
theorem four_dvd_order {p m n : ℕ} [Fact p.Prime] (hp : p%4=3) (hm : p^2 ∣ m)
    (hn : p ∣ n) (h₂ : ¬ p^2 ∣ n) (H : HadamardModular.HasMH m n) : 4 ∣ n := by
  classical
  obtain ⟨A, -, hA⟩ := (HadamardModular.hasMH_iff_integer m n).mp H
  obtain ⟨c, he⟩ := hn
  have hc : ¬ p ∣ c := by rintro ⟨z,hz⟩; exact h₂ ⟨z, by rw [he,hz,pow_two,Nat.mul_assoc]⟩
  have g (i j) : (A*A.transpose) i j ≡ (if i=j then (p:ℤ)*c else 0) [ZMOD (p:ℤ)^2] := by
    convert (hA i j).of_dvd (show (p:ℤ)^2 ∣ (m:ℤ) by exact_mod_cast hm) using 2
    exact_mod_cast he.symm
  let D := A.map (Int.castRingHom (ZMod p))
  have rankHalf : 2*D.rank = n := twice_rank hc A g
  have hzero : D*D.transpose = 0 := by
    ext i j
    have hg := (g i j).of_dvd (dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0))
    have hz := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hg
    simpa [D, Matrix.mul_apply, Matrix.transpose_apply, apply_ite] using hz
  have hs := square_discriminant D hzero rankHalf
  by_contra hh
  have ho : Odd D.rank := ⟨D.rank/2,by omega⟩
  rw [ho.neg_one_pow] at hs
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hs) hp

#print axioms square_discriminant
#print axioms four_dvd_order

end HadamardPrimeSquareObstruction
