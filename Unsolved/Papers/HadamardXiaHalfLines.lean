import Mathlib

/-!
STATUS: KNOWN

# Difference counts of unions of half-lines in a plane over `ZMod q`, `q ≡ 3 (mod 4)`

Source: M. Xia, T. Xia, J. Seberry and G. Zuo, *A new method for constructing
T-matrices*, Australas. J. Combin. 32 (2005) 61–78, Lemma 1 and Lemma 2, which
the paper quotes from M. Xia and G. Liu, J. Statist. Plann. Inference 51 (1996)
283–291. This file formalizes that half-line difference calculus in the form
used by `search/Wiki2/xia_difference_sets_blueprint.md` (Lemmas 2–4 there).

Informal statement. Let `q ≡ 3 (mod 4)` be prime, `V` a vector space over
`ZMod q`, and `D ⊆ V ∖ {0}` a finite set stable under multiplication by the
nonzero squares (a union of open half-lines). Fix `z ≠ 0` and a linear
functional `lam` whose kernel is the line through `z` (in the plane,
`lam = det(·, z)`). Then with `n₀ = [z ∈ D] + [-z ∈ D]` and
`d = #{x ∈ D | lam x = 1} - #{x ∈ D | lam x = -1}`,

* `((q-1)/2) * d = ∑ x ∈ D, χ (lam x)` for the quadratic character `χ`, and
* if `#D = q * ((q-1)/2)`, then
  `4 * #{x ∈ D | x + z ∈ D} = q² - 2q + q * n₀ * (n₀ - 2) + d²`.

Proof idea. Multiplication by a nonzero square and the reflection `w ↦ -w`
preserve the number of solutions of `y - x = w` in `D`, and `-1` is a
non-square, so the count is the same at every nonzero multiple of `z`. Summing
over the `q - 1` multiples counts the ordered pairs of distinct points of `D`
on a common level set of `lam`. The level sets at squares all have one size, at
non-squares another, and the level set at zero is `D ∩ (ZMod q) z`.

The paper's Lemma 1 (i)–(iii) and Lemma 2 (31) are the same count split by
pairs of half-lines; `search/Wiki2/xia_difference_sets_check.py` checks both
forms exactly for all primes `q ≡ 3 (mod 8)` up to 83. Literature check: the
statement is a reformulation of the cited lemmas; nothing here is new.
-/

namespace HadamardXiaHalfLines
open Finset

variable {q : ℕ} [Fact q.Prime]

local notation "χ" => quadraticChar (ZMod q)

theorem ringChar_ne_two (hq : q % 4 = 3) : ringChar (ZMod q) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  intro h
  omega

/-- For `q ≡ 3 (mod 4)` the quadratic character is odd. -/
theorem chi_neg (hq : q % 4 = 3) (t : ZMod q) : χ (-t) = -χ t := by
  have h1 : χ (-1) = -1 := by
    rw [quadraticChar_neg_one (ringChar_ne_two hq), ZMod.card, ZMod.χ₄_nat_three_mod_four hq]
  rw [← neg_one_mul t, map_mul, h1, neg_one_mul]

theorem ne_zero_of_chi_eq_one {t : ZMod q} (ht : χ t = 1) : t ≠ 0 := by
  rintro rfl
  simp at ht

theorem chi_inv_eq_one {t : ZMod q} (ht : χ t = 1) : χ t⁻¹ = 1 := by
  have h := map_mul χ t t⁻¹
  rw [mul_inv_cancel₀ (ne_zero_of_chi_eq_one ht), map_one, ht, one_mul] at h
  exact h.symm

/-- Splitting a sum over `ZMod q` by the value of the quadratic character. -/
theorem sum_split (f : ZMod q → ℤ) :
    ∑ t, f t = f 0 + ∑ t with χ t = 1, f t + ∑ t with χ t = -1, f t := by
  have maps : ∀ t ∈ (univ : Finset (ZMod q)), χ t ∈ ({0, 1, -1} : Finset ℤ) := by
    intro t _
    by_cases h : t = 0
    · simp [h]
    · rcases quadraticChar_dichotomy h with h | h <;> simp [h]
  rw [← sum_fiberwise_of_maps_to maps f]
  have zero : (univ.filter fun t : ZMod q => χ t = 0) = {0} := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact quadraticChar_eq_zero_iff
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, zero, sum_singleton]
  ring

variable (q) in
/-- The number of nonzero squares, written as the size of a level set of the character. -/
def half : ℕ := (univ.filter fun t : ZMod q => χ t = 1).card

theorem card_nonsquares (hq : q % 4 = 3) :
    (univ.filter fun t : ZMod q => χ t = -1).card = half q := by
  have image : (univ.filter fun t : ZMod q => χ t = -1) =
      (univ.filter fun t : ZMod q => χ t = 1).image (fun t => -t) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      exact ⟨-t, by rw [chi_neg hq, h]; norm_num, neg_neg t⟩
    · rintro ⟨u, hu, rfl⟩
      rw [chi_neg hq, hu]
  rw [image, card_image_of_injective _ neg_injective, half]

theorem two_half_add_one (hq : q % 4 = 3) : 2 * half q + 1 = q := by
  have h := sum_split (q := q) (fun _ => 1)
  simp only [sum_const, card_univ, ZMod.card, card_nonsquares hq] at h
  have h' : (q : ℤ) = 1 + half q + half q := by
    simpa [half] using h
  omega

theorem half_eq (hq : q % 4 = 3) : half q = (q - 1) / 2 := by
  have := two_half_add_one hq
  omega

variable {V : Type*} [AddCommGroup V] [Module (ZMod q) V]

variable (q) in
/-- A finite union of open half-lines: the origin is absent and the set is stable under
multiplication by nonzero squares. -/
def IsHalfLineSet (D : Finset V) : Prop :=
  (0 : V) ∉ D ∧ ∀ x ∈ D, ∀ t : ZMod q, χ t = 1 → t • x ∈ D

variable [DecidableEq V]

/-- The coefficient of `w` in `D D⁽⁻¹⁾`: the number of `x ∈ D` with `x + w ∈ D`. -/
def shiftCount (D : Finset V) (w : V) : ℕ := (D.filter fun x => x + w ∈ D).card

/-- The size of a level set of a functional on `D`. -/
def fiber (lam : V →ₗ[ZMod q] ZMod q) (D : Finset V) (t : ZMod q) : ℕ :=
  (D.filter fun x => lam x = t).card

theorem shiftCount_smul_le {D : Finset V} (hD : IsHalfLineSet q D) {t : ZMod q}
    (ht : χ t = 1) (w : V) : shiftCount D w ≤ shiftCount D (t • w) := by
  refine card_le_card_of_injOn (fun x => t • x) ?_ ?_
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨hD.2 x hx.1 t ht, by rw [← smul_add]; exact hD.2 _ hx.2 t ht⟩
  · intro x _ y _ h
    exact smul_right_injective V (ne_zero_of_chi_eq_one ht) h

theorem shiftCount_smul {D : Finset V} (hD : IsHalfLineSet q D) {t : ZMod q}
    (ht : χ t = 1) (w : V) : shiftCount D (t • w) = shiftCount D w := by
  apply le_antisymm
  · have h := shiftCount_smul_le hD (chi_inv_eq_one ht) (t • w)
    rwa [inv_smul_smul₀ (ne_zero_of_chi_eq_one ht)] at h
  · exact shiftCount_smul_le hD ht w

theorem shiftCount_neg_le (D : Finset V) (w : V) : shiftCount D w ≤ shiftCount D (-w) := by
  refine card_le_card_of_injOn (fun x => x + w) ?_ ?_
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨hx.2, by simpa using hx.1⟩
  · intro x _ y _ h
    exact add_right_cancel h

theorem shiftCount_neg (D : Finset V) (w : V) : shiftCount D (-w) = shiftCount D w := by
  apply le_antisymm
  · have h := shiftCount_neg_le D (-w)
    rwa [neg_neg] at h
  · exact shiftCount_neg_le D w

/-- Lemma 2 of the blueprint: the count is constant along a punctured line. -/
theorem shiftCount_smul_of_ne_zero (hq : q % 4 = 3) {D : Finset V} (hD : IsHalfLineSet q D)
    {c : ZMod q} (hc : c ≠ 0) (z : V) : shiftCount D (c • z) = shiftCount D z := by
  rcases quadraticChar_dichotomy hc with h | h
  · exact shiftCount_smul hD h z
  · have h' : χ (-c) = 1 := by rw [chi_neg hq, h]; norm_num
    have e : c • z = -((-c) • z) := by simp
    rw [e, shiftCount_neg, shiftCount_smul hD h']

omit [DecidableEq V] in
theorem fiber_mul_le (lam : V →ₗ[ZMod q] ZMod q) {D : Finset V} (hD : IsHalfLineSet q D)
    {u : ZMod q} (hu : χ u = 1) (t : ZMod q) : fiber lam D t ≤ fiber lam D (u * t) := by
  refine card_le_card_of_injOn (fun x => u • x) ?_ ?_
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨hD.2 x hx.1 u hu, by rw [map_smul, hx.2, smul_eq_mul]⟩
  · intro x _ y _ h
    exact smul_right_injective V (ne_zero_of_chi_eq_one hu) h

omit [DecidableEq V] in
theorem fiber_mul (lam : V →ₗ[ZMod q] ZMod q) {D : Finset V} (hD : IsHalfLineSet q D)
    {u : ZMod q} (hu : χ u = 1) (t : ZMod q) : fiber lam D (u * t) = fiber lam D t := by
  apply le_antisymm
  · have h := fiber_mul_le lam hD (chi_inv_eq_one hu) (u * t)
    rwa [inv_mul_cancel_left₀ (ne_zero_of_chi_eq_one hu)] at h
  · exact fiber_mul_le lam hD hu t

omit [DecidableEq V] in
theorem fiber_of_chi_one (lam : V →ₗ[ZMod q] ZMod q) {D : Finset V} (hD : IsHalfLineSet q D)
    {t : ZMod q} (ht : χ t = 1) : fiber lam D t = fiber lam D 1 := by
  have h := fiber_mul lam hD ht 1
  rwa [mul_one] at h

omit [DecidableEq V] in
theorem fiber_of_chi_neg_one (hq : q % 4 = 3) (lam : V →ₗ[ZMod q] ZMod q) {D : Finset V}
    (hD : IsHalfLineSet q D) {t : ZMod q} (ht : χ t = -1) :
    fiber lam D t = fiber lam D (-1) := by
  have h' : χ (-t) = 1 := by rw [chi_neg hq, ht]; norm_num
  have h := fiber_mul lam hD h' (-1)
  rwa [neg_mul_neg, mul_one] at h

omit [DecidableEq V] in
/-- Sums of a function of `lam x` over `D`, grouped by level sets. -/
theorem sum_comp_fiber (lam : V →ₗ[ZMod q] ZMod q) (D : Finset V) (g : ZMod q → ℤ) :
    ∑ x ∈ D, g (lam x) = ∑ t, (fiber lam D t : ℤ) * g t := by
  rw [← sum_fiberwise D lam fun x => g (lam x)]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul, fiber]

omit [DecidableEq V] in
/-- A sum over level sets, evaluated with the two level sizes at `±1`. -/
theorem sum_fiber_split (hq : q % 4 = 3) (lam : V →ₗ[ZMod q] ZMod q) {D : Finset V}
    (hD : IsHalfLineSet q D) (g : ℤ → ℤ) (c : ZMod q → ℤ) (c1 cm : ℤ)
    (h1 : ∀ t, χ t = 1 → c t = c1) (hm : ∀ t, χ t = -1 → c t = cm) :
    ∑ t, g (fiber lam D t) * c t =
      g (fiber lam D 0) * c 0 + half q * (g (fiber lam D 1) * c1) +
        half q * (g (fiber lam D (-1)) * cm) := by
  rw [sum_split]
  have e1 : ∑ t with χ t = 1, g (fiber lam D t) * c t =
      ∑ t with χ t = 1, g (fiber lam D 1) * c1 :=
    sum_congr rfl fun t ht => by
      rw [fiber_of_chi_one lam hD (mem_filter.mp ht).2, h1 t (mem_filter.mp ht).2]
  have em : ∑ t with χ t = -1, g (fiber lam D t) * c t =
      ∑ t with χ t = -1, g (fiber lam D (-1)) * cm :=
    sum_congr rfl fun t ht => by
      rw [fiber_of_chi_neg_one hq lam hD (mem_filter.mp ht).2, hm t (mem_filter.mp ht).2]
  rw [e1, em, sum_const, sum_const, card_nonsquares hq]
  simp [half]

/-- Lemma 3 of the blueprint, first half: summing the count over a punctured line counts
ordered pairs of points of `D` on a common level set. -/
theorem sum_shiftCount_add_card (lam : V →ₗ[ZMod q] ZMod q) {z : V} (hz : z ≠ 0)
    (hlz : lam z = 0) (hker : ∀ x, lam x = 0 → ∃ c : ZMod q, x = c • z) (D : Finset V) :
    ∑ c ∈ (univ : Finset (ZMod q)).erase 0, shiftCount D (c • z) + D.card =
      ∑ x ∈ D, fiber lam D (lam x) := by
  have swap : ∑ c ∈ (univ : Finset (ZMod q)).erase 0, shiftCount D (c • z) =
      ∑ x ∈ D, (((univ : Finset (ZMod q)).erase 0).filter fun c => x + c • z ∈ D).card := by
    simp_rw [shiftCount, card_filter]
    exact sum_comm
  rw [swap, card_eq_sum_ones, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have mem : x ∈ D.filter fun y => lam y = lam x := mem_filter.mpr ⟨hx, rfl⟩
  rw [fiber, ← card_erase_add_one mem]
  congr 1
  refine card_bij (fun c _ => x + c • z) ?_ ?_ ?_
  · intro c hc
    obtain ⟨hc0, hcD⟩ := mem_filter.mp hc
    have c0 : c ≠ 0 := (mem_erase.mp hc0).1
    refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨hcD, by simp [hlz]⟩⟩
    intro h
    exact (smul_ne_zero c0 hz) (by simpa using h)
  · intro c _ c' _ h
    exact smul_left_injective (ZMod q) hz (add_left_cancel h)
  · intro y hy
    obtain ⟨hne, hy⟩ := mem_erase.mp hy
    obtain ⟨hyD, hlam⟩ := mem_filter.mp hy
    obtain ⟨c, hc⟩ := hker (y - x) (by rw [map_sub, hlam, sub_self])
    have hyx : y = x + c • z := by rw [← hc]; abel
    refine ⟨c, mem_filter.mpr ⟨mem_erase.mpr ⟨?_, mem_univ c⟩, hyx ▸ hyD⟩, hyx.symm⟩
    rintro rfl
    exact hne (by simpa using hyx)

/-- The level set at zero consists of the half-lines of `D` on the line through `z`. -/
theorem fiber_zero (hq : q % 4 = 3) (lam : V →ₗ[ZMod q] ZMod q) {z : V} (hz : z ≠ 0)
    (hlz : lam z = 0) (hker : ∀ x, lam x = 0 → ∃ c : ZMod q, x = c • z) {D : Finset V}
    (hD : IsHalfLineSet q D) :
    fiber lam D 0 = half q * ((if z ∈ D then 1 else 0) + (if -z ∈ D then 1 else 0)) := by
  have image : (D.filter fun x => lam x = 0) =
      ((univ.filter fun c : ZMod q => χ c = 1 ∧ z ∈ D) ∪
        (univ.filter fun c : ZMod q => χ c = -1 ∧ -z ∈ D)).image fun c => c • z := by
    ext x
    simp only [mem_filter, mem_image, mem_union, mem_univ, true_and]
    constructor
    · rintro ⟨hxD, hx⟩
      obtain ⟨c, rfl⟩ := hker x hx
      have c0 : c ≠ 0 := by
        rintro rfl
        exact hD.1 (by simpa using hxD)
      refine ⟨c, ?_, rfl⟩
      rcases quadraticChar_dichotomy c0 with h | h
      · have h2 := hD.2 _ hxD c⁻¹ (chi_inv_eq_one h)
        rw [inv_smul_smul₀ c0] at h2
        exact Or.inl ⟨h, h2⟩
      · have h' : χ (-c) = 1 := by rw [chi_neg hq, h]; norm_num
        have h2 := hD.2 _ hxD (-c)⁻¹ (chi_inv_eq_one h')
        have e : (-c)⁻¹ • c • z = -z := by
          rw [show c • z = (-c) • (-z) by simp, inv_smul_smul₀ (neg_ne_zero.mpr c0)]
        rw [e] at h2
        exact Or.inr ⟨h, h2⟩
    · rintro ⟨c, h | h, rfl⟩
      · exact ⟨hD.2 z h.2 c h.1, by simp [hlz]⟩
      · have h' : χ (-c) = 1 := by rw [chi_neg hq, h.1]; norm_num
        have h2 := hD.2 _ h.2 (-c) h'
        rw [show (-c) • (-z) = c • z by simp] at h2
        exact ⟨h2, by simp [hlz]⟩
  have disjoint : Disjoint (univ.filter fun c : ZMod q => χ c = 1 ∧ z ∈ D)
      (univ.filter fun c : ZMod q => χ c = -1 ∧ -z ∈ D) := by
    rw [disjoint_left]
    intro c h1 h2
    have a := (mem_filter.mp h1).2.1
    have b := (mem_filter.mp h2).2.1
    rw [a] at b
    norm_num at b
  rw [fiber, image, card_image_of_injective _ (smul_left_injective (ZMod q) hz),
    card_union_of_disjoint disjoint, mul_add]
  congr 1
  · by_cases h : z ∈ D <;> simp [h, half]
  · by_cases h : -z ∈ D
    · rw [if_pos h, mul_one, ← card_nonsquares hq]
      congr 1
      ext c
      simp only [mem_filter, mem_univ, true_and, h, and_true]
    · simp [h]

/-- Lemma 4 of the blueprint. For a set of `q` half-lines, the number of representations of
`z ≠ 0` as a difference is determined by the number `n₀` of half-lines of `D` on the line
through `z` and by the character sum of `D` against a functional vanishing on that line. -/
theorem four_mul_shiftCount (hq : q % 4 = 3) (lam : V →ₗ[ZMod q] ZMod q) {z : V} (hz : z ≠ 0)
    (hlz : lam z = 0) (hker : ∀ x, lam x = 0 → ∃ c : ZMod q, x = c • z) {D : Finset V}
    (hD : IsHalfLineSet q D) (hcard : D.card = q * ((q - 1) / 2)) :
    ∃ d : ℤ, (((q - 1) / 2 : ℕ) : ℤ) * d = ∑ x ∈ D, (χ (lam x) : ℤ) ∧
      4 * (shiftCount D z : ℤ) = (q : ℤ) ^ 2 - 2 * q +
        q * ((((if z ∈ D then 1 else 0) + (if -z ∈ D then 1 else 0) : ℕ) : ℤ) *
          ((((if z ∈ D then 1 else 0) + (if -z ∈ D then 1 else 0) : ℕ) : ℤ) - 2)) + d ^ 2 := by
  set n0 : ℕ := (if z ∈ D then 1 else 0) + (if -z ∈ D then 1 else 0) with hn0
  set a : ℤ := ((fiber lam D 1 : ℕ) : ℤ) with ha
  set b : ℤ := ((fiber lam D (-1) : ℕ) : ℤ) with hb
  set s : ℕ := half q with hs
  have hs2 : (q : ℤ) = 2 * s + 1 := by
    have := two_half_add_one hq
    omega
  have spos : (s : ℤ) ≠ 0 := by
    have := (Fact.out : q.Prime).two_le
    omega
  rw [← half_eq hq] at hcard ⊢
  have k0 : (fiber lam D 0 : ℤ) = s * n0 := by
    rw [fiber_zero hq lam hz hlz hker hD, ← hn0, ← hs, Nat.cast_mul]
  -- level sizes add up to the size of `D`
  have total : (q : ℤ) * s = s * n0 + s * a + s * b := by
    have h := sum_comp_fiber lam D fun _ => 1
    rw [sum_const, nsmul_eq_mul, mul_one, hcard] at h
    have h2 := sum_fiber_split hq lam hD (fun k => k) (fun _ => 1) 1 1 (fun _ _ => rfl)
      fun _ _ => rfl
    simp only [mul_one] at h h2
    rw [h2, k0] at h
    push_cast at h
    linarith
  -- the character sum
  have char : ∑ x ∈ D, (χ (lam x) : ℤ) = s * (a - b) := by
    rw [sum_comp_fiber lam D fun t => χ t]
    have h2 := sum_fiber_split hq lam hD (fun k => k) (fun t => χ t) 1 (-1) (fun _ h => h)
      fun _ h => h
    rw [h2]
    simp
    ring
  -- the double count
  have pairs : ((q : ℤ) - 1) * shiftCount D z + q * s =
      (s * n0) ^ 2 + s * a ^ 2 + s * b ^ 2 := by
    have h := sum_shiftCount_add_card lam hz hlz hker D
    rw [sum_congr rfl fun c hc => shiftCount_smul_of_ne_zero hq hD (mem_erase.mp hc).1 z,
      sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, smul_eq_mul, hcard] at h
    have h3 : ((∑ x ∈ D, fiber lam D (lam x) : ℕ) : ℤ) =
        ∑ t, (fiber lam D t : ℤ) * (fiber lam D t : ℤ) := by
      rw [Nat.cast_sum]
      exact sum_comp_fiber lam D fun t => (fiber lam D t : ℤ)
    have h2 := sum_fiber_split hq lam hD (fun k => k * k) (fun _ => 1) 1 1 (fun _ _ => rfl)
      fun _ _ => rfl
    simp only [mul_one] at h2
    rw [h2, k0] at h3
    have h4 := congrArg (Nat.cast : ℕ → ℤ) h
    rw [h3] at h4
    have q1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
      have := (Fact.out : q.Prime).two_le
      omega
    push_cast at h4
    rw [q1] at h4
    linarith
  have total' : (q : ℤ) = n0 + a + b := by
    apply mul_left_cancel₀ spos
    linarith
  have pairs' : 2 * (shiftCount D z : ℤ) + q = s * (n0 : ℤ) ^ 2 + a ^ 2 + b ^ 2 := by
    apply mul_left_cancel₀ spos
    linear_combination pairs - (shiftCount D z : ℤ) * hs2
  refine ⟨a - b, by rw [char], ?_⟩
  linear_combination 2 * pairs' - (a + b + q - n0) * total' - (n0 : ℤ) ^ 2 * hs2

#print axioms shiftCount_smul_of_ne_zero
#print axioms sum_shiftCount_add_card
#print axioms fiber_zero
#print axioms four_mul_shiftCount
end HadamardXiaHalfLines
