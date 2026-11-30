import Unsolved.Papers.HadamardXiaOctic

/-!
STATUS: KNOWN

# The four supplementary difference sets of Xia, Xia, Seberry and Zuo at prime `q ≡ 3 (mod 8)`

Source: M. Xia, T. Xia, J. Seberry and G. Zuo, *A new method for constructing
T-matrices*, Australas. J. Combin. 32 (2005) 61–78, equation (36), Theorem 6 and
the remark on even multiplicities before Theorem 7.

Informal statement (`xia_sets`). For every prime `q ≡ 3 (mod 8)` the group
`ZMod q × ZMod q` contains four subsets `D₀, …, D₃` of size `q (q - 1) / 2` such
that every point lies in an even number of them and every nonzero `s` has
exactly `q (q - 2)` representations `s = y - x` with `x, y` in the same `Dᵢ`.

Construction, as in (36). Identify `ZMod q × ZMod q` with `K = F_q[i]`, let
`C_j` be the octic classes of `K` and choose in each of the four classes of
lines `C_j ∪ C_{j+4}` (`j = 0, 1, 2, 3`, each made of `2m + 1` lines, `q = 8m + 3`)
a set `H_j` of `m` punctured lines (any choice works, `sets_spec`). Then

* `D₀ = H₃ ∪ C₀ ∪ C₁ ∪ C₂`,
* `D₁ = H₀ ∪ ((C₁ ∪ C₅) ∖ H₁) ∪ H₂ ∪ C₃`,
* `D₂ = H₁ ∪ C₂ ∪ C₃ ∪ C₄`,
* `D₃ = ((C₀ ∪ C₄) ∖ H₀) ∪ H₂ ∪ H₃ ∪ C₅`.

Proof, following `search/Wiki2/xia_difference_sets_blueprint.md`. Each `Dᵢ` is a
union of `q` half-lines, so `HadamardXiaHalfLines.four_mul_shiftCount` gives
`4 Nᵢ(z) = q² - 2q + q n₀ᵢ (n₀ᵢ - 2) + dᵢ²`. For every `z ≠ 0` exactly two of the
four sets contain exactly one half of the line through `z`, and the `dᵢ` are
combinations of the class sums `W j z` whose squares add up to `2q` by
`HadamardXiaOctic.sum_W_sq` and `HadamardXiaOctic.sum_W_adjacent`. The proof
does not use the paper's Theorem 1 identity (6), the octic multiplication
table (29), or the decomposition `q = x² + 2y²`.

`search/Wiki2/xia_difference_sets_check.py` checks the three properties
exactly, in the form stated here, for all primes `q ≡ 3 (mod 8)` up to 83.
This is a formalization of a published theorem; nothing here is new.
-/

namespace HadamardXiaSets
open Finset QuadraticAlgebra HadamardXiaHalfLines HadamardXiaOctic

variable {q : ℕ} [Fact q.Prime] [hq : Fact (q % 8 = 3)]

local notation "χ" => quadraticChar (ZMod q)

/-- The union of the octic classes with index in `T`. -/
noncomputable def K8 (T : Finset (ZMod 8)) : Finset (K q) :=
  univ.filter fun x => x ≠ 0 ∧ kappa x ∈ T

theorem mem_K8 {T : Finset (ZMod 8)} {x : K q} : x ∈ K8 T ↔ x ≠ 0 ∧ kappa x ∈ T := by
  simp [K8]

theorem K8_filter (T : Finset (ZMod 8)) {j : ZMod 8} (hj : j ∈ T) :
    (K8 T : Finset (K q)).filter (fun x => kappa x = j) = cls j := by
  ext x
  simp only [mem_filter, mem_K8, mem_cls]
  constructor
  · rintro ⟨⟨h0, -⟩, h⟩
    exact ⟨h0, h⟩
  · rintro ⟨h0, h⟩
    exact ⟨⟨h0, h ▸ hj⟩, h⟩

theorem card_K8 (T : Finset (ZMod 8)) : (K8 T : Finset (K q)).card = T.card * E q := by
  rw [card_eq_sum_card_fiberwise (f := kappa) (t := T) fun x hx => (mem_K8.mp hx).2,
    sum_congr rfl fun j hj => by rw [K8_filter T hj, card_cls], sum_const, smul_eq_mul]

theorem sum_K8 (T : Finset (ZMod 8)) (f : K q → ℤ) :
    ∑ x ∈ K8 T, f x = ∑ j ∈ T, ∑ x ∈ cls j, f x := by
  rw [← sum_fiberwise_of_maps_to (fun x hx => (mem_K8.mp hx).2) f]
  exact sum_congr rfl fun j hj => by rw [K8_filter T hj]

theorem disjoint_of_subset_K8 {A B : Finset (K q)} {T T' : Finset (ZMod 8)}
    (hA : A ⊆ K8 T) (hB : B ⊆ K8 T') (h : Disjoint T T') : Disjoint A B := by
  rw [disjoint_left]
  intro x hxA hxB
  exact disjoint_left.mp h (mem_K8.mp (hA hxA)).2 (mem_K8.mp (hB hxB)).2

theorem union_subset_K8 {A B : Finset (K q)} {T T' : Finset (ZMod 8)}
    (hA : A ⊆ K8 T) (hB : B ⊆ K8 T') : A ∪ B ⊆ K8 (T ∪ T') := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact mem_K8.mpr ⟨(mem_K8.mp (hA h)).1, mem_union_left _ (mem_K8.mp (hA h)).2⟩
  · exact mem_K8.mpr ⟨(mem_K8.mp (hB h)).1, mem_union_right _ (mem_K8.mp (hB h)).2⟩

/-- A union of punctured lines through the origin. -/
def IsCone (H : Finset (K q)) : Prop :=
  (0 : K q) ∉ H ∧ ∀ x ∈ H, ∀ c : ZMod q, c ≠ 0 → c • x ∈ H

omit hq in
theorem IsCone.halfLine {H : Finset (K q)} (hH : IsCone H) : IsHalfLineSet q H :=
  ⟨hH.1, fun x hx t ht => hH.2 x hx t (ne_zero_of_chi_eq_one ht)⟩

omit hq in
theorem IsCone.union {A B : Finset (K q)} (hA : IsCone A) (hB : IsCone B) : IsCone (A ∪ B) := by
  refine ⟨by simp [hA.1, hB.1], fun x hx c c0 => ?_⟩
  rcases mem_union.mp hx with h | h
  · exact mem_union_left _ (hA.2 x h c c0)
  · exact mem_union_right _ (hB.2 x h c c0)

omit hq in
theorem IsCone.sdiff {A B : Finset (K q)} (hA : IsCone A) (hB : IsCone B) : IsCone (A \ B) := by
  refine ⟨fun h => hA.1 (mem_sdiff.mp h).1, fun x hx c c0 => ?_⟩
  obtain ⟨hxA, hxB⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨hA.2 x hxA c c0, fun h => hxB ?_⟩
  have h2 := hB.2 _ h c⁻¹ (inv_ne_zero c0)
  rwa [inv_smul_smul₀ c0] at h2

omit hq in
theorem IsCone.neg_mem {H : Finset (K q)} (hH : IsCone H) (x : K q) : -x ∈ H ↔ x ∈ H := by
  have one : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  constructor
  · intro h
    have h2 := hH.2 _ h (-1) one
    rwa [neg_one_smul, neg_neg] at h2
  · intro h
    have h2 := hH.2 _ h (-1) one
    rwa [neg_one_smul] at h2

/-- A cone has vanishing half-line character sums. -/
theorem IsCone.sum_eq_zero {H : Finset (K q)} (hH : IsCone H) (z : K q) :
    ∑ x ∈ H, (χ (det x z) : ℤ) = 0 := by
  have h : ∑ x ∈ H, (χ (det x z) : ℤ) = ∑ x ∈ H, -(χ (det x z) : ℤ) := by
    refine sum_equiv (Equiv.neg (K q)) (fun x => by simpa using (hH.neg_mem x).symm) ?_
    intro x _
    rw [Equiv.neg_apply, det_neg_left, chi_neg mod_four, neg_neg]
  rw [sum_neg_distrib] at h
  omega

theorem halfLine_K8 (T : Finset (ZMod 8)) : IsHalfLineSet q (K8 T : Finset (K q)) := by
  refine ⟨fun h => (mem_K8.mp h).1 rfl, fun x hx t ht => ?_⟩
  obtain ⟨x0, hxT⟩ := mem_K8.mp hx
  exact mem_K8.mpr ⟨smul_ne_zero_of_chi ht x0, by rwa [kappa_smul ht x0]⟩

theorem cone_K8 (T : Finset (ZMod 8)) (hT : ∀ j ∈ T, j + 4 ∈ T) :
    IsCone (K8 T : Finset (K q)) := by
  refine ⟨fun h => (mem_K8.mp h).1 rfl, fun x hx c c0 => ?_⟩
  obtain ⟨x0, hxT⟩ := mem_K8.mp hx
  refine mem_K8.mpr ⟨smul_ne_zero c0 x0, ?_⟩
  rcases quadraticChar_dichotomy c0 with h | h
  · rwa [kappa_smul h x0]
  · rw [kappa_smul_neg h x0]
    exact hT _ hxT

omit hq in
theorem halfLine_union {A B : Finset (K q)} (hA : IsHalfLineSet q A) (hB : IsHalfLineSet q B) :
    IsHalfLineSet q (A ∪ B) := by
  refine ⟨by simp [hA.1, hB.1], fun x hx t ht => ?_⟩
  rcases mem_union.mp hx with h | h
  · exact mem_union_left _ (hA.2 x h t ht)
  · exact mem_union_right _ (hB.2 x h t ht)

omit hq in
/-- A cone contains subcones with any admissible number of lines. -/
theorem exists_cone {A : Finset (K q)} (hA : IsCone A) : ∀ k : ℕ, k * (q - 1) ≤ A.card →
    ∃ H : Finset (K q), H ⊆ A ∧ IsCone H ∧ H.card = k * (q - 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨∅, empty_subset _, ⟨by simp, by simp⟩, by simp⟩
  | succ k ih =>
    intro hk
    have expand : (k + 1) * (q - 1) = k * (q - 1) + (q - 1) := by ring
    obtain ⟨H, hHA, hH, hcard⟩ := ih (by omega)
    have q2 := (Fact.out : q.Prime).two_le
    have nonempty : (A \ H).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hHA, hcard]
      omega
    obtain ⟨x, hx⟩ := nonempty
    obtain ⟨hxA, hxH⟩ := mem_sdiff.mp hx
    have x0 : x ≠ 0 := fun h => hA.1 (h ▸ hxA)
    let O : Finset (K q) := ((univ : Finset (ZMod q)).erase 0).image fun c => c • x
    have hO : O.card = q - 1 := by
      rw [card_image_of_injective _ (smul_left_injective (ZMod q) x0),
        card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    have disjoint : Disjoint H O := by
      rw [disjoint_left]
      intro y hyH hyO
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hyO
      have c0 := (mem_erase.mp hc).1
      have h2 := hH.2 _ hyH c⁻¹ (inv_ne_zero c0)
      rw [inv_smul_smul₀ c0] at h2
      exact hxH h2
    refine ⟨H ∪ O, union_subset hHA ?_, ⟨?_, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
      exact hA.2 x hxA c (mem_erase.mp hc).1
    · rw [mem_union, not_or]
      refine ⟨hH.1, fun h0 => ?_⟩
      obtain ⟨c, hc, h⟩ := mem_image.mp h0
      exact smul_ne_zero (mem_erase.mp hc).1 x0 h
    · intro y hy c c0
      rcases mem_union.mp hy with hy | hy
      · exact mem_union_left _ (hH.2 y hy c c0)
      · obtain ⟨d, hd, rfl⟩ := mem_image.mp hy
        refine mem_union_right _ (mem_image.mpr
          ⟨c * d, mem_erase.mpr ⟨mul_ne_zero c0 (mem_erase.mp hd).1, mem_univ _⟩, ?_⟩)
        rw [mul_smul]
    · rw [card_union_of_disjoint disjoint, hcard, hO, expand]

/-- `q / 8` punctured lines inside a class of lines `C_j ∪ C_{j+4}`. -/
theorem exists_lines (T : Finset (ZMod 8)) (hT : ∀ j ∈ T, j + 4 ∈ T) (h2 : T.card = 2) :
    ∃ H : Finset (K q), H ⊆ K8 T ∧ IsCone H ∧ H.card = q / 8 * (q - 1) := by
  refine exists_cone (cone_K8 T hT) (q / 8) ?_
  obtain ⟨m, hm, hE⟩ := exists_m (q := q)
  rw [card_K8, h2, hE, show q / 8 = m by omega, show q - 1 = 8 * m + 2 by omega]
  nlinarith

/-- The number of halves of the line through `z` that lie in `D`. -/
def halves (D : Finset (K q)) (z : K q) : ℕ :=
  (if z ∈ D then 1 else 0) + (if -z ∈ D then 1 else 0)

/-- The conclusion of the half-line count for a set whose unpaired half-lines are the classes
in `T`. -/
def Piece (D : Finset (K q)) (T : Finset (ZMod 8)) : Prop :=
  D.card = q * ((q - 1) / 2) ∧ ∀ z : K q, z ≠ 0 →
    ∃ d : ℤ, (((q - 1) / 2 : ℕ) : ℤ) * d = ∑ j ∈ T, W j z ∧
      4 * (shiftCount D z : ℤ) = (q : ℤ) ^ 2 - 2 * q +
        q * ((halves D z : ℤ) * ((halves D z : ℤ) - 2)) + d ^ 2

/-- One of the four sets: a cone `P` together with the classes in `T`. -/
theorem piece {P : Finset (K q)} {T T' : Finset (ZMod 8)} (hP : IsCone P) (hPT : P ⊆ K8 T')
    (hT : Disjoint T' T) (hcard : P.card + T.card * E q = q * ((q - 1) / 2)) :
    Piece (P ∪ K8 T) T := by
  have disjoint : Disjoint P (K8 T : Finset (K q)) :=
    disjoint_of_subset_K8 hPT (subset_refl _) hT
  have card : (P ∪ K8 T).card = q * ((q - 1) / 2) := by
    rw [card_union_of_disjoint disjoint, card_K8, hcard]
  refine ⟨card, fun z hz => ?_⟩
  obtain ⟨d, h1, h2⟩ := four_mul_shiftCount mod_four (detL z) hz (det_self z)
    (fun x h => eq_smul_of_det_eq_zero hz h) (halfLine_union hP.halfLine (halfLine_K8 T)) card
  refine ⟨d, ?_, h2⟩
  rw [h1, sum_union disjoint]
  simp only [detL_apply]
  rw [hP.sum_eq_zero z, zero_add, sum_K8]
  rfl

/-- A family of `q / 8` punctured lines inside the classes in `T`. -/
def Good (T : Finset (ZMod 8)) (H : Finset (K q)) : Prop :=
  H ⊆ K8 T ∧ IsCone H ∧ H.card = q / 8 * (q - 1)

theorem piece0 {H3 : Finset (K q)} (g3 : Good {3, 7} H3) :
    Piece (H3 ∪ K8 {0, 1, 2}) {0, 1, 2} := by
  obtain ⟨m, hm, hE⟩ := exists_m (q := q)
  refine piece g3.2.1 g3.1 (by decide) ?_
  rw [g3.2.2, show ({0, 1, 2} : Finset (ZMod 8)).card = 3 by decide, hE,
    show q / 8 = m by omega, show q - 1 = 8 * m + 2 by omega,
    show (8 * m + 2) / 2 = 4 * m + 1 by omega, hm]
  ring

theorem piece2 {H1 : Finset (K q)} (g1 : Good {1, 5} H1) :
    Piece (H1 ∪ K8 {2, 3, 4}) {2, 3, 4} := by
  obtain ⟨m, hm, hE⟩ := exists_m (q := q)
  refine piece g1.2.1 g1.1 (by decide) ?_
  rw [g1.2.2, show ({2, 3, 4} : Finset (ZMod 8)).card = 3 by decide, hE,
    show q / 8 = m by omega, show q - 1 = 8 * m + 2 by omega,
    show (8 * m + 2) / 2 = 4 * m + 1 by omega, hm]
  ring

/-- The size of a union of two families and the complement of a third in its class of lines. -/
theorem card_three {A B C S : Finset (K q)} {TA TB TS : Finset (ZMod 8)} (gA : Good TA A)
    (gB : Good TB B) (gS : Good TS S) (hC : C = K8 TS \ S) (hTS : TS.card = 2)
    (hAC : Disjoint A C) (hACB : Disjoint (A ∪ C) B) :
    (A ∪ C ∪ B).card + 1 * E q = q * ((q - 1) / 2) := by
  obtain ⟨m, hm, hE⟩ := exists_m (q := q)
  have kC : C.card + S.card = 2 * E q := by
    rw [hC, card_sdiff_add_card_eq_card gS.1, card_K8, hTS]
  rw [card_union_of_disjoint hACB, card_union_of_disjoint hAC, gA.2.2, gB.2.2, hE,
    show q / 8 = m by omega, show q - 1 = 8 * m + 2 by omega,
    show (8 * m + 2) / 2 = 4 * m + 1 by omega,
    show q * (4 * m + 1) = (8 * m + 3) * (4 * m + 1) by rw [hm]]
  rw [gS.2.2, hE, show q / 8 = m by omega, show q - 1 = 8 * m + 2 by omega] at kC
  nlinarith

theorem piece1 {H0 H1 H2 : Finset (K q)} (g0 : Good {0, 4} H0) (g1 : Good {1, 5} H1)
    (g2 : Good {2, 6} H2) : Piece (H0 ∪ (K8 {1, 5} \ H1) ∪ H2 ∪ K8 {3}) {3} := by
  have sub : (K8 {1, 5} \ H1 : Finset (K q)) ⊆ K8 {1, 5} := sdiff_subset
  have cone : IsCone (K8 {1, 5} \ H1 : Finset (K q)) := (cone_K8 _ (by decide)).sdiff g1.2.1
  refine piece ((g0.2.1.union cone).union g2.2.1)
    (union_subset_K8 (union_subset_K8 g0.1 sub) g2.1) (by decide) ?_
  exact card_three g0 g2 g1 rfl (by decide) (disjoint_of_subset_K8 g0.1 sub (by decide))
    (disjoint_of_subset_K8 (union_subset_K8 g0.1 sub) g2.1 (by decide))

theorem piece3 {H0 H2 H3 : Finset (K q)} (g0 : Good {0, 4} H0) (g2 : Good {2, 6} H2)
    (g3 : Good {3, 7} H3) : Piece (K8 {0, 4} \ H0 ∪ H2 ∪ H3 ∪ K8 {5}) {5} := by
  have sub : (K8 {0, 4} \ H0 : Finset (K q)) ⊆ K8 {0, 4} := sdiff_subset
  have cone : IsCone (K8 {0, 4} \ H0 : Finset (K q)) := (cone_K8 _ (by decide)).sdiff g0.2.1
  refine piece ((cone.union g2.2.1).union g3.2.1)
    (union_subset_K8 (union_subset_K8 sub g2.1) g3.1) (by decide) ?_
  have h := card_three g2 g3 g0 rfl (by decide)
    (disjoint_of_subset_K8 g2.1 sub (by decide))
    (disjoint_of_subset_K8 (union_subset_K8 g2.1 sub) g3.1 (by decide))
  rwa [union_comm H2 (K8 {0, 4} \ H0)] at h

/-- The membership pattern of the four sets, as a function of the octic index of a point and of
its membership in the four chosen families of lines. -/
def memB (k : ZMod 8) (h0 h1 h2 h3 : Bool) : Fin 4 → Bool :=
  ![decide (h3 = true ∨ k = 0 ∨ k = 1 ∨ k = 2),
    decide (h0 = true ∨ ((k = 1 ∨ k = 5) ∧ h1 = false) ∨ h2 = true ∨ k = 3),
    decide (h1 = true ∨ k = 2 ∨ k = 3 ∨ k = 4),
    decide (((k = 0 ∨ k = 4) ∧ h0 = false) ∨ h2 = true ∨ h3 = true ∨ k = 5)]

/-- The number of halves of the line through a point that lie in the `i`-th set. -/
def nB (k : ZMod 8) (h0 h1 h2 h3 : Bool) (i : Fin 4) : ℕ :=
  (if memB k h0 h1 h2 h3 i = true then 1 else 0) +
    (if memB (k + 4) h0 h1 h2 h3 i = true then 1 else 0)

/-- Even multiplicities, and exactly two sets meet a given line in exactly one half. -/
theorem memB_spec : ∀ (k : ZMod 8) (h0 h1 h2 h3 : Bool),
    (h0 = true → k = 0 ∨ k = 4) → (h1 = true → k = 1 ∨ k = 5) →
    (h2 = true → k = 2 ∨ k = 6) → (h3 = true → k = 3 ∨ k = 7) →
    Even (univ.filter fun i : Fin 4 => memB k h0 h1 h2 h3 i = true).card ∧
      (nB k h0 h1 h2 h3 0 : ℤ) * ((nB k h0 h1 h2 h3 0 : ℤ) - 2) +
        (nB k h0 h1 h2 h3 1 : ℤ) * ((nB k h0 h1 h2 h3 1 : ℤ) - 2) +
        (nB k h0 h1 h2 h3 2 : ℤ) * ((nB k h0 h1 h2 h3 2 : ℤ) - 2) +
        (nB k h0 h1 h2 h3 3 : ℤ) * ((nB k h0 h1 h2 h3 3 : ℤ) - 2) = -2 := by
  decide +kernel

/-- The four sets of equation (36). -/
noncomputable def sets (H0 H1 H2 H3 : Finset (K q)) : Fin 4 → Finset (K q) :=
  ![H3 ∪ K8 {0, 1, 2}, H0 ∪ (K8 {1, 5} \ H1) ∪ H2 ∪ K8 {3}, H1 ∪ K8 {2, 3, 4},
    K8 {0, 4} \ H0 ∪ H2 ∪ H3 ∪ K8 {5}]

theorem mem_K8_of_ne {T : Finset (ZMod 8)} {x : K q} (hx : x ≠ 0) : x ∈ K8 T ↔ kappa x ∈ T := by
  simp [mem_K8, hx]

/-- Membership in the four sets in terms of the octic index and the chosen lines. -/
theorem mem_sets (H0 H1 H2 H3 : Finset (K q)) {x : K q} (hx : x ≠ 0) (i : Fin 4) :
    x ∈ sets H0 H1 H2 H3 i ↔
      memB (kappa x) (decide (x ∈ H0)) (decide (x ∈ H1)) (decide (x ∈ H2)) (decide (x ∈ H3)) i
        = true := by
  fin_cases i
  · change x ∈ H3 ∪ K8 {0, 1, 2} ↔ decide (decide (x ∈ H3) = true ∨ kappa x = 0 ∨ kappa x = 1 ∨
      kappa x = 2) = true
    simp only [mem_union, mem_K8_of_ne hx, mem_insert, mem_singleton, decide_eq_true_eq]
  · change x ∈ H0 ∪ (K8 {1, 5} \ H1) ∪ H2 ∪ K8 {3} ↔ decide (decide (x ∈ H0) = true ∨
      ((kappa x = 1 ∨ kappa x = 5) ∧ decide (x ∈ H1) = false) ∨ decide (x ∈ H2) = true ∨
      kappa x = 3) = true
    simp only [mem_union, mem_sdiff, mem_K8_of_ne hx, mem_insert, mem_singleton,
      decide_eq_true_eq, decide_eq_false_iff_not]
    tauto
  · change x ∈ H1 ∪ K8 {2, 3, 4} ↔ decide (decide (x ∈ H1) = true ∨ kappa x = 2 ∨ kappa x = 3 ∨
      kappa x = 4) = true
    simp only [mem_union, mem_K8_of_ne hx, mem_insert, mem_singleton, decide_eq_true_eq]
  · change x ∈ K8 {0, 4} \ H0 ∪ H2 ∪ H3 ∪ K8 {5} ↔ decide (((kappa x = 0 ∨ kappa x = 4) ∧
      decide (x ∈ H0) = false) ∨ decide (x ∈ H2) = true ∨ decide (x ∈ H3) = true ∨
      kappa x = 5) = true
    simp only [mem_union, mem_sdiff, mem_K8_of_ne hx, mem_insert, mem_singleton,
      decide_eq_true_eq, decide_eq_false_iff_not]
    tauto

theorem zero_notMem_sets {H0 H1 H2 H3 : Finset (K q)} (g0 : Good {0, 4} H0)
    (g1 : Good {1, 5} H1) (g2 : Good {2, 6} H2) (g3 : Good {3, 7} H3) (i : Fin 4) :
    (0 : K q) ∉ sets H0 H1 H2 H3 i := by
  have e0 := g0.2.1.1
  have e1 := g1.2.1.1
  have e2 := g2.2.1.1
  have e3 := g3.2.1.1
  fin_cases i
  · change (0 : K q) ∉ H3 ∪ K8 {0, 1, 2}
    simp [mem_K8, e3]
  · change (0 : K q) ∉ H0 ∪ (K8 {1, 5} \ H1) ∪ H2 ∪ K8 {3}
    simp [mem_K8, e0, e2]
  · change (0 : K q) ∉ H1 ∪ K8 {2, 3, 4}
    simp [mem_K8, e1]
  · change (0 : K q) ∉ K8 {0, 4} \ H0 ∪ H2 ∪ H3 ∪ K8 {5}
    simp [mem_K8, e2, e3]

/-- A chosen line lies in its class of lines. -/
theorem side {H0 H1 H2 H3 : Finset (K q)} (g0 : Good {0, 4} H0) (g1 : Good {1, 5} H1)
    (g2 : Good {2, 6} H2) (g3 : Good {3, 7} H3) (x : K q) :
    (decide (x ∈ H0) = true → kappa x = 0 ∨ kappa x = 4) ∧
    (decide (x ∈ H1) = true → kappa x = 1 ∨ kappa x = 5) ∧
    (decide (x ∈ H2) = true → kappa x = 2 ∨ kappa x = 6) ∧
    (decide (x ∈ H3) = true → kappa x = 3 ∨ kappa x = 7) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa using (mem_K8.mp (g0.1 (of_decide_eq_true h))).2
  · simpa using (mem_K8.mp (g1.1 (of_decide_eq_true h))).2
  · simpa using (mem_K8.mp (g2.1 (of_decide_eq_true h))).2
  · simpa using (mem_K8.mp (g3.1 (of_decide_eq_true h))).2

theorem halves_sets {H0 H1 H2 H3 : Finset (K q)} (g0 : Good {0, 4} H0) (g1 : Good {1, 5} H1)
    (g2 : Good {2, 6} H2) (g3 : Good {3, 7} H3) {z : K q} (hz : z ≠ 0) (i : Fin 4) :
    halves (sets H0 H1 H2 H3 i) z =
      nB (kappa z) (decide (z ∈ H0)) (decide (z ∈ H1)) (decide (z ∈ H2)) (decide (z ∈ H3)) i := by
  rw [nB, halves]
  simp only [mem_sets H0 H1 H2 H3 hz i, mem_sets H0 H1 H2 H3 (neg_ne_zero.mpr hz) i,
    kappa_neg hz, g0.2.1.neg_mem, g1.2.1.neg_mem, g2.2.1.neg_mem, g3.2.1.neg_mem]

/-- The squares of the four normalized character sums add up to `2q`. -/
theorem sum_sq_eq {z : K q} (hz : z ≠ 0) {d0 d1 d2 d3 : ℤ}
    (e0 : (((q - 1) / 2 : ℕ) : ℤ) * d0 = ∑ j ∈ ({0, 1, 2} : Finset (ZMod 8)), W j z)
    (e1 : (((q - 1) / 2 : ℕ) : ℤ) * d1 = ∑ j ∈ ({3} : Finset (ZMod 8)), W j z)
    (e2 : (((q - 1) / 2 : ℕ) : ℤ) * d2 = ∑ j ∈ ({2, 3, 4} : Finset (ZMod 8)), W j z)
    (e3 : (((q - 1) / 2 : ℕ) : ℤ) * d3 = ∑ j ∈ ({5} : Finset (ZMod 8)), W j z) :
    d0 ^ 2 + d1 ^ 2 + d2 ^ 2 + d3 ^ 2 = 2 * (q : ℤ) := by
  obtain ⟨m, hm, -⟩ := exists_m (q := q)
  have hs : (q - 1) / 2 = 4 * m + 1 := by omega
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton] at e0 e2
  rw [sum_singleton] at e1 e3
  have w4 : W 4 z = -W 0 z := by
    have h := W_add_four 0 z
    rwa [zero_add] at h
  have w5 : W 5 z = -W 1 z := W_add_four 1 z
  have w6 : W 6 z = -W 2 z := W_add_four 2 z
  have w7 : W 7 z = -W 3 z := W_add_four 3 z
  have squares : W 0 z * W 0 z + W 1 z * W 1 z + W 2 z * W 2 z + W 3 z * W 3 z +
      W 4 z * W 4 z + W 5 z * W 5 z + W 6 z * W 6 z + W 7 z * W 7 z =
      ((q - 1) / 2 : ℕ) * ((q : ℤ) * (q - 1)) :=
    (Fin.sum_univ_eight fun j : ZMod 8 => W j z * W j z).symm.trans (sum_W_sq hz)
  have adjacent : W 0 z * W 1 z + W 1 z * W 2 z + W 2 z * W 3 z + W 3 z * W 4 z +
      W 4 z * W 5 z + W 5 z * W 6 z + W 6 z * W 7 z + W 7 z * W 0 z = 0 :=
    (Fin.sum_univ_eight fun j : ZMod 8 => W j z * W (j + 1) z).symm.trans (sum_W_adjacent z)
  rw [w4, w5, w6, w7] at squares adjacent
  rw [w4] at e2
  rw [w5] at e3
  rw [hs] at e0 e1 e2 e3 squares
  have hq' : (q : ℤ) = 8 * m + 3 := by exact_mod_cast hm
  have spos : ((4 * m + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ (pow_ne_zero 2 spos)
  push_cast at e0 e1 e2 e3 squares ⊢
  linear_combination (((4 * m + 1 : ℤ)) * d0 + (W 0 z + (W 1 z + W 2 z))) * e0 +
    (((4 * m + 1 : ℤ)) * d1 + W 3 z) * e1 +
    (((4 * m + 1 : ℤ)) * d2 + (W 2 z + (W 3 z + -W 0 z))) * e2 +
    (((4 * m + 1 : ℤ)) * d3 + -W 1 z) * e3 + squares + adjacent +
    (2 * (4 * m + 1 : ℤ) ^ 2 - (4 * m + 1 : ℤ) * (q - 1) +
      ((8 * m + 2 : ℤ) * q - 32 * m ^ 2 - 20 * m - 3)) * hq'

/-- Theorem 6 of the paper in the field coordinates, for every admissible choice of the four
families of lines. -/
theorem sets_spec {H0 H1 H2 H3 : Finset (K q)} (g0 : Good {0, 4} H0) (g1 : Good {1, 5} H1)
    (g2 : Good {2, 6} H2) (g3 : Good {3, 7} H3) :
    (∀ i, (sets H0 H1 H2 H3 i).card = q * ((q - 1) / 2)) ∧
    (∀ x, Even (univ.filter fun i : Fin 4 => x ∈ sets H0 H1 H2 H3 i).card) ∧
    ∀ z : K q, z ≠ 0 → ∑ i, shiftCount (sets H0 H1 H2 H3 i) z = q * (q - 2) := by
  have p0 : Piece (sets H0 H1 H2 H3 0) {0, 1, 2} := piece0 g3
  have p1 : Piece (sets H0 H1 H2 H3 1) {3} := piece1 g0 g1 g2
  have p2 : Piece (sets H0 H1 H2 H3 2) {2, 3, 4} := piece2 g1
  have p3 : Piece (sets H0 H1 H2 H3 3) {5} := piece3 g0 g2 g3
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact p0.1
    · exact p1.1
    · exact p2.1
    · exact p3.1
  · intro x
    by_cases hx : x = 0
    · have none : ∀ i : Fin 4, x ∉ sets H0 H1 H2 H3 i := fun i => hx ▸ zero_notMem_sets g0 g1 g2 g3 i
      simp [none]
    · obtain ⟨a0, a1, a2, a3⟩ := side g0 g1 g2 g3 x
      have h := (memB_spec (kappa x) _ _ _ _ a0 a1 a2 a3).1
      simpa only [mem_sets H0 H1 H2 H3 hx] using h
  · intro z hz
    obtain ⟨d0, e0, f0⟩ := p0.2 z hz
    obtain ⟨d1, e1, f1⟩ := p1.2 z hz
    obtain ⟨d2, e2, f2⟩ := p2.2 z hz
    obtain ⟨d3, e3, f3⟩ := p3.2 z hz
    obtain ⟨a0, a1, a2, a3⟩ := side g0 g1 g2 g3 z
    have lines := (memB_spec (kappa z) _ _ _ _ a0 a1 a2 a3).2
    rw [halves_sets g0 g1 g2 g3 hz] at f0 f1 f2 f3
    have dsum := sum_sq_eq hz e0 e1 e2 e3
    have total : (4 : ℤ) * ((∑ i, shiftCount (sets H0 H1 H2 H3 i) z : ℕ) : ℤ) =
        4 * ((q : ℤ) * (q - 2)) := by
      rw [Fin.sum_univ_four]
      push_cast
      linear_combination f0 + f1 + f2 + f3 + (q : ℤ) * lines + dsum
    have q2 := (Fact.out : q.Prime).two_le
    have cast : ((q * (q - 2) : ℕ) : ℤ) = (q : ℤ) * (q - 2) := by
      push_cast [Nat.cast_sub q2]
      ring
    have final : ((∑ i, shiftCount (sets H0 H1 H2 H3 i) z : ℕ) : ℤ) =
        ((q * (q - 2) : ℕ) : ℤ) := by
      rw [cast]
      linarith
    exact_mod_cast final

/-- Theorem 6 of the paper in the field coordinates: admissible families of lines exist. -/
theorem exists_sets : ∃ D : Fin 4 → Finset (K q),
    (∀ i, (D i).card = q * ((q - 1) / 2)) ∧
    (∀ x, Even (univ.filter fun i : Fin 4 => x ∈ D i).card) ∧
    ∀ z : K q, z ≠ 0 → ∑ i, shiftCount (D i) z = q * (q - 2) := by
  obtain ⟨H0, g0⟩ : ∃ H : Finset (K q), Good {0, 4} H := exists_lines _ (by decide) (by decide)
  obtain ⟨H1, g1⟩ : ∃ H : Finset (K q), Good {1, 5} H := exists_lines _ (by decide) (by decide)
  obtain ⟨H2, g2⟩ : ∃ H : Finset (K q), Good {2, 6} H := exists_lines _ (by decide) (by decide)
  obtain ⟨H3, g3⟩ : ∃ H : Finset (K q), Good {3, 7} H := exists_lines _ (by decide) (by decide)
  exact ⟨sets H0 H1 H2 H3, sets_spec g0 g1 g2 g3⟩

/-- The additive identification of `F_q[i]` with `ZMod q × ZMod q`. -/
def coords (q : ℕ) : K q ≃ ZMod q × ZMod q := equivProd (-1 : ZMod q) 0

omit hq in
theorem coords_symm_add (x s : ZMod q × ZMod q) :
    (coords q).symm (x + s) = (coords q).symm x + (coords q).symm s :=
  QuadraticAlgebra.ext rfl rfl

/-- **Theorem 6 of Xia, Xia, Seberry and Zuo** with the even multiplicities used before their
Theorem 7, in exactly the form of `HadamardAllModuli.XiaDifferenceSets`. -/
theorem xia_sets (q : ℕ) [Fact q.Prime] (h : q % 8 = 3) :
    ∃ D : Fin 4 → Finset (ZMod q × ZMod q),
      (∀ i, (D i).card = q * ((q - 1) / 2)) ∧
      (∀ x, Even ((Finset.univ : Finset (Fin 4)).filter (fun i => x ∈ D i)).card) ∧
      ∀ s, s ≠ 0 →
        ∑ i, (Finset.univ.filter (fun x => x ∈ D i ∧ x + s ∈ D i)).card = q * (q - 2) := by
  have : Fact (q % 8 = 3) := ⟨h⟩
  obtain ⟨D, card, even, count⟩ := exists_sets (q := q)
  refine ⟨fun i => (D i).map (coords q).toEmbedding, fun i => ?_, fun x => ?_, fun s hs => ?_⟩
  · rw [card_map, card i]
  · simpa only [mem_map_equiv] using even ((coords q).symm x)
  · have s0 : (coords q).symm s ≠ 0 := by
      intro h0
      apply hs
      have h1 := congrArg (coords q) h0
      rw [Equiv.apply_symm_apply] at h1
      rw [h1]
      rfl
    rw [← count _ s0]
    refine sum_congr rfl fun i _ => ?_
    rw [shiftCount]
    refine card_equiv (coords q).symm fun x => ?_
    simp only [mem_filter, mem_univ, true_and, mem_map_equiv, coords_symm_add]

#print axioms exists_cone
#print axioms piece
#print axioms memB_spec
#print axioms sets_spec
#print axioms exists_sets
#print axioms xia_sets
end HadamardXiaSets
