import Unsolved.Papers.HadamardConferenceBlock
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The point–hyperplane incidence matrix of finite projective space

Use the standard dot-product polarity to index both points and hyperplanes
by the lines in the coordinate vector space. The number of projective
points in a subspace of vector dimension `s` is `1+t+…+t^(s-1)`. The
orthogonal complement of one line has codimension one and that of two
distinct lines has codimension two. These classical parameters provide the
finite incidence input to the conference-block construction.
-/

namespace HadamardProjectiveDesign

open scoped LinearAlgebra.Projectivization BigOperators
open Projectivization

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Lines contained in a subspace are precisely its own projective points. -/
private noncomputable def subspacePoints (S : Submodule F V) :
    ℙ F S ≃ {x : ℙ F V // x.rep ∈ S} := by
  let f := Projectivization.map S.subtype S.subtype_injective
  have mem (x : ℙ F S) : (f x).rep ∈ S := by
    induction x using Projectivization.ind with
    | h x hx =>
      change (mk F (x : V) _).rep ∈ S
      obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep F (x : V) (Subtype.coe_injective.ne hx)
      rw [← ha]
      exact S.smul_mem a.val x.property
  apply Equiv.ofBijective (fun x => ⟨f x,mem x⟩)
  constructor
  · intro x y h
    exact Projectivization.map_injective S.subtype S.subtype_injective (congrArg Subtype.val h)
  · rintro ⟨y,hy⟩
    let x : S := ⟨y.rep,hy⟩
    have hx : x ≠ 0 := fun hz => y.rep_nonzero (congrArg Subtype.val hz)
    refine ⟨mk F x hx,Subtype.ext ?_⟩
    exact mk_rep y

/-- Number of points in the projectivization of a vector space of rank `s`. -/
def pointsOfRank (t s : ℕ) : ℕ := ∑ i ∈ Finset.range s, t^i

private theorem cardinal_of_condition [Fintype F] (S : Submodule F V)
    (p : ℙ F V → Prop) (hp : ∀ x, p x ↔ x.rep ∈ S) :
    Nat.card {x // p x} = pointsOfRank (Fintype.card F) (Module.finrank F S) := by
  calc
    _ = Nat.card {x : ℙ F V // x.rep ∈ S} :=
      Nat.card_congr (Equiv.subtypeEquivRight hp)
    _ = Nat.card (ℙ F S) := Nat.card_congr (subspacePoints S).symm
    _ = _ := by simpa [pointsOfRank,Nat.card_eq_fintype_card] using
                  Projectivization.card_of_finrank F S rfl

variable (F) (d : ℕ)

/-- `PG(d,F)` in homogeneous coordinates. -/
abbrev Points := ℙ F (Fin (d+1) → F)

noncomputable scoped instance [Fintype F] : Fintype (Points F d) := Fintype.ofFinite _

/-- The binary incidence matrix of points and polar hyperplanes. -/
noncomputable def incidence (R : Type*) [Zero R] [One R] : Matrix (Points F d) (Points F d) R :=
  fun x y => open Classical in if x.orthogonal y then 1 else 0

variable [Fintype F]

theorem point_count : Fintype.card (Points F d) = pointsOfRank (Fintype.card F) (d+1) := by
  simpa [pointsOfRank,Nat.card_eq_fintype_card] using
    Projectivization.card_of_finrank F (Fin (d+1) → F) (n := d+1) (by simp)

variable {F d}

private abbrev form : LinearMap.BilinForm F (Fin (d+1) → F) := dotProductBilin F F

omit [Fintype F] in
private theorem nondegenerate : (form (F := F) (d := d)).Nondegenerate := by
  constructor
  · exact fun x h => dotProduct_eq_zero x h
  · intro x h
    exact dotProduct_eq_zero x (fun y => (dotProduct_comm x y).trans (h y))

omit [Fintype F] in
private theorem orth_rep (x y : Points F d) : x.orthogonal y ↔ x.rep ⬝ᵥ y.rep = 0 := by
  conv_lhs => rw [← x.mk_rep,← y.mk_rep]
  exact orthogonal_mk _ _

omit [Fintype F] in
private theorem span_condition (s : Set (Fin (d+1) → F)) (z : Points F d) :
    z.rep ∈ (form (F := F) (d := d)).orthogonal (Submodule.span F s) ↔
      ∀ u ∈ s, u ⬝ᵥ z.rep = 0 := by
  change Submodule.span F s ≤ (form.flip z.rep).ker ↔ _
  rw [Submodule.span_le]
  rfl

theorem row_count (x : Points F d) :
    Nat.card {y : Points F d // x.orthogonal y} = pointsOfRank (Fintype.card F) d := by
  let S := (form (F := F) (d := d)).orthogonal x.submodule
  have rank : Module.finrank F S = d := by
    simp [S,LinearMap.BilinForm.finrank_orthogonal (nondegenerate (F := F) (d := d)),x.finrank_submodule]
  refine (cardinal_of_condition S _ ?_).trans (congrArg _ rank)
  intro y
  simp only [orth_rep,S,x.submodule_eq]
  rw [span_condition]
  simp

theorem pair_count (x y : Points F d) (hne : x ≠ y) :
    Nat.card {z : Points F d // x.orthogonal z ∧ y.orthogonal z} =
      pointsOfRank (Fintype.card F) (d-1) := by
  classical
  let W := Submodule.span F ({x.rep,y.rep} : Set (Fin (d+1) → F))
  let S := (form (F := F) (d := d)).orthogonal W
  have hxy : x.rep ≠ y.rep := by
    intro h
    apply hne
    rw [← x.mk_rep,← y.mk_rep]
    congr
  have dim : Module.finrank F W = 2 := by
    simpa [W,hxy] using finrank_span_set_eq_card (x.linearIndepOn_pair y)
  have rank : Module.finrank F S = d-1 := by
    simp [S,LinearMap.BilinForm.finrank_orthogonal (nondegenerate (F := F) (d := d)),dim]
  refine (cardinal_of_condition S _ ?_).trans (congrArg _ rank)
  intro z
  simp only [orth_rep,S,W]
  rw [span_condition]
  simp

private theorem sum_indicator {α R : Type*} [Fintype α] [AddCommMonoidWithOne R]
    (p : α → Prop) [DecidablePred p] :
    (∑ x, if p x then (1 : R) else 0) = Nat.card {x // p x} := by
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Incidence row and column sums are `1+t+⋯+t^(d-1)`. For a pair of
distinct rows, replacing `d` by `d-1` gives their inner product. -/
theorem incidence_counts (R : Type*) [CommRing R] :
    let D := incidence F d R
    let k : R := pointsOfRank (Fintype.card F) d
    let l : R := pointsOfRank (Fintype.card F) (d-1)
    (∀ i j, D i j = 0 ∨ D i j = 1) ∧
    (∀ i, ∑ t, D i t = k) ∧ (∀ j, ∑ t, D t j = k) ∧
    ∀ i j, i ≠ j → ∑ t, D i t * D j t = l := by
  classical
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    unfold incidence
    split <;> simp
  · intro i
    unfold incidence
    rw [sum_indicator,row_count]
  · intro j
    unfold incidence
    simp_rw [orthogonal_comm (w := j)]
    rw [sum_indicator,row_count]
  · intro i j h
    have entry (t : Points F d) : incidence F d R i t * incidence F d R j t =
        if i.orthogonal t ∧ j.orthogonal t then 1 else 0 := by
      by_cases hi : i.orthogonal t <;> by_cases hj : j.orthogonal t <;> simp [incidence,hi,hj]
    simp only [entry]
    rw [sum_indicator,pair_count i j h]

/-- Supply the actual projective point–hyperplane matrix to the conference
construction. Only the two numerical conditions in the result ring remain. -/
theorem paley_projective_block (K R : Type*) [Field K] [Fintype K] [DecidableEq K]
    [CommRing R] [DecidableEq (Points F d)] (ho : ringChar K ≠ 2)
    (balance : 2*(pointsOfRank (Fintype.card F) d : R) = pointsOfRank (Fintype.card F) (d+1))
    (hq : (Fintype.card K : R) * ((pointsOfRank (Fintype.card F) (d+1) : R)-1) = 1) :
    let M := HadamardCharacterBlock.block (HadamardConferenceBlock.paley K R)
      (HadamardConferenceBlock.signed (incidence F d R))
    (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    ∀ i j, ∑ t, M i t * M j t =
      if i=j then (Fintype.card (Option K × Points F d) : R) else 0 := by
  obtain ⟨hbin,hrow,hcol,hpair⟩ := incidence_counts (F := F) (d := d) R
  apply HadamardConferenceBlock.paley_incidence_block K R ho hbin hrow hcol hpair
  · simpa [point_count] using balance
  · simpa [point_count] using hq

#print axioms point_count
#print axioms incidence_counts
#print axioms paley_projective_block

end HadamardProjectiveDesign
