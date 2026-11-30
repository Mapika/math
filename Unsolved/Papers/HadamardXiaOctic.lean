import Unsolved.Papers.HadamardXiaHalfLines

/-!
STATUS: KNOWN

# Octic classes of `F_q[i]`, `q ≡ 3 (mod 8)`, and their half-line character sums

Source: M. Xia, T. Xia, J. Seberry and G. Zuo, *A new method for constructing
T-matrices*, Australas. J. Combin. 32 (2005) 61–78, Sections 2 and 3. The
identity `(|X₃|-|X₄|)² + (|X₅|-|X₆|)² + (|X₇|-|X₈|)² = q`, which the paper takes
from reference [16] (Xia, Xia and Seberry, Discrete Appl. Math. 145 (2005)
498–504), is the instance `z = 1` of `sum_W_sq` below.

Informal statement. Let `q ≡ 3 (mod 8)` be prime and `K = F_q[i]`, `i² = -1`.
Every nonzero `x ∈ K` has an octic index `kappa x ∈ ZMod 8` with
`kappa (x * y) = kappa x + kappa y`, `kappa (t • x) = kappa x` for nonzero squares
`t ∈ F_q`, `kappa (t • x) = kappa x + 4` for non-squares, and `kappa (1 + i) = 1`. Put `W j z = ∑ χ (det (x, z))` over the class `kappa x = j`,
with `χ` the quadratic character of `F_q`. Then for every `z ≠ 0`

* `W (j + 4) z = -W j z`,
* `∑ j, (W j z)² = ((q-1)/2) * (q * (q-1))`  (`sum_W_sq`),
* `∑ j, W j z * W (j + 1) z = 0`              (`sum_W_adjacent`),

and every class has `(q² - 1) / 8` elements.

Proof idea. Multiplication by `a ≠ 0` shifts the classes by `kappa a` and
multiplies `det` by the norm of `a`, so both sums are constant on `K ∖ {0}`.
Summed over all `z` they reduce to `∑ z, χ (det (x, z)) χ (det (y, z))`, which
vanishes for independent `x, y` because `z ↦ (det (x, z), det (y, z))` is a
bijection onto `F_q × F_q`. Dependent pairs lie in classes that differ by `0`
or `4`. These are Lemmas 5–8 of
`search/Wiki2/xia_difference_sets_blueprint.md`; the paper instead derives the
full octic multiplication table (its Theorem 3), which is not needed here.
`search/Wiki2/xia_difference_sets_check.py` checks both identities exactly at
every `z` for all primes `q ≡ 3 (mod 8)` up to 83.
-/

namespace HadamardXiaOctic
open Finset QuadraticAlgebra HadamardXiaHalfLines

variable {q : ℕ} [Fact q.Prime] [hq : Fact (q % 8 = 3)]

local notation "χ" => quadraticChar (ZMod q)

omit [Fact q.Prime] in
theorem mod_four : q % 4 = 3 := by
  have := hq.out
  omega

instance nonresidue : Fact (∀ r : ZMod q, r ^ 2 ≠ -1 + 0 * r) := ⟨by
  intro r h
  have square : IsSquare (-1 : ZMod q) := ⟨r, by rw [← sq, h]; ring⟩
  exact ZMod.exists_sq_eq_neg_one_iff.mp square mod_four⟩

/-- The field `F_q[i]` with `q²` elements, in the coordinates `re + im * i`. -/
abbrev K (q : ℕ) : Type := QuadraticAlgebra (ZMod q) (-1) 0

instance : Fintype (K q) := Fintype.ofEquiv _ (equivProd (-1 : ZMod q) 0).symm

omit hq in
theorem card_K : Fintype.card (K q) = q ^ 2 := by
  rw [Fintype.card_congr (equivProd (-1 : ZMod q) 0), Fintype.card_prod, ZMod.card, sq]

/-- The exponent `(q² - 1) / 8` of the octic power map. -/
def E (q : ℕ) : ℕ := (q ^ 2 - 1) / 8

omit [Fact q.Prime] in
theorem exists_m : ∃ m, q = 8 * m + 3 ∧ E q = (4 * m + 1) * (2 * m + 1) := by
  have h := hq.out
  refine ⟨q / 8, by omega, ?_⟩
  have e : q ^ 2 = 8 * ((4 * (q / 8) + 1) * (2 * (q / 8) + 1)) + 1 := by
    have : q = 8 * (q / 8) + 3 := by omega
    nth_rewrite 1 [this]
    ring
  rw [E, e]
  omega

omit [Fact q.Prime] in
theorem eight_mul_E : 8 * E q = q ^ 2 - 1 := by
  obtain ⟨m, hm, hE⟩ := exists_m (q := q)
  rw [hE, hm]
  have : (8 * m + 3) ^ 2 = 8 * ((4 * m + 1) * (2 * m + 1)) + 1 := by ring
  omega

omit [Fact q.Prime] in
theorem two_mul_E : 2 * E q = (q - 1) * ((q + 1) / 4) := by
  obtain ⟨m, hm, hE⟩ := exists_m (q := q)
  rw [hE, hm, show 8 * m + 3 - 1 = 2 * (4 * m + 1) by omega,
    show (8 * m + 3 + 1) / 4 = 2 * m + 1 by omega]
  ring

omit [Fact q.Prime] in
theorem odd_E : Odd (E q) := by
  obtain ⟨m, -, hE⟩ := exists_m (q := q)
  rw [hE]
  exact Odd.mul ⟨2 * m, by ring⟩ ⟨m, by ring⟩

theorem two_ne_zero' : (2 : ZMod q) ≠ 0 := by
  have h := hq.out
  intro h2
  have h3 : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h2
  rw [ZMod.natCast_eq_zero_iff] at h3
  have := Nat.le_of_dvd (by norm_num) h3
  omega

theorem pow_E_of_chi_one {t : ZMod q} (ht : χ t = 1) : t ^ E q = 1 := by
  have t0 := ne_zero_of_chi_eq_one ht
  obtain ⟨u, rfl⟩ := (quadraticChar_one_iff_isSquare t0).mp ht
  have u0 : u ≠ 0 := fun h => t0 (by simp [h])
  rw [← sq, ← pow_mul, two_mul_E, pow_mul, ZMod.pow_card_sub_one_eq_one u0, one_pow]

/-- The octic power map. -/
def theta (x : K q) : K q := x ^ E q

theorem theta_mul (x y : K q) : theta (x * y) = theta x * theta y := mul_pow x y _

theorem theta_pow_eight {x : K q} (hx : x ≠ 0) : theta x ^ 8 = 1 := by
  rw [theta, ← pow_mul, mul_comm, eight_mul_E, ← card_K]
  exact FiniteField.pow_card_sub_one_eq_one x hx

theorem theta_smul {t : ZMod q} (ht : χ t = 1) (x : K q) : theta (t • x) = theta x := by
  rw [← C_mul_eq_smul, theta_mul, theta, ← C_pow, pow_E_of_chi_one ht, C_one, one_mul]

theorem theta_neg (x : K q) : theta (-x) = -theta x := odd_E.neg_pow x

/-- The element `1 + i`, a non-square of `K`. -/
def gen : K q := ⟨1, 1⟩

/-- The primitive eighth root of unity `(1 + i) ^ ((q² - 1) / 8)`. -/
def zeta : K q := theta gen

theorem gen_pow_four : (gen : K q) ^ 4 = QuadraticAlgebra.C (-4) := by
  ext
  · simp [gen, pow_succ]
    ring
  · simp [gen, pow_succ]

theorem zeta_pow_four : (zeta : K q) ^ 4 = -1 := by
  have four : χ (4 : ZMod q) = 1 := by
    rw [show (4 : ZMod q) = 2 * 2 by norm_num, map_mul, ← sq, quadraticChar_sq_one two_ne_zero']
  rw [zeta, theta, ← pow_mul, mul_comm, pow_mul, gen_pow_four, ← C_pow, odd_E.neg_pow,
    pow_E_of_chi_one four, C_neg, C_one]

theorem neg_one_ne_one_K : (-1 : K q) ≠ 1 := by
  intro h
  have h2 := congrArg QuadraticAlgebra.re h
  simp only [re_neg, re_one] at h2
  apply two_ne_zero' (q := q)
  linear_combination -h2

theorem zeta_primitive : IsPrimitiveRoot (zeta : K q) 8 := by
  have h8 : (zeta : K q) ^ 2 ^ (2 + 1) = 1 := by
    rw [show 2 ^ (2 + 1) = 4 * 2 by norm_num, pow_mul, zeta_pow_four]
    norm_num
  have h4 : ¬(zeta : K q) ^ 2 ^ 2 = 1 := by
    rw [show 2 ^ 2 = 4 by norm_num, zeta_pow_four]
    exact neg_one_ne_one_K
  have order := orderOf_eq_prime_pow h4 h8
  have prim := IsPrimitiveRoot.orderOf (zeta : K q)
  rw [order] at prim
  exact prim

theorem zeta_pow_eight : (zeta : K q) ^ 8 = 1 := zeta_primitive.pow_eq_one

theorem exists_index {x : K q} (hx : x ≠ 0) : ∃ j : ZMod 8, theta x = zeta ^ j.val := by
  obtain ⟨i, hi, h⟩ := zeta_primitive.eq_pow_of_pow_eq_one (theta_pow_eight hx)
  exact ⟨(i : ZMod 8), by rw [ZMod.val_natCast_of_lt hi, h]⟩

/-- The octic index of a nonzero element; the value at zero is irrelevant. -/
noncomputable def kappa (x : K q) : ZMod 8 :=
  if hx : x = 0 then 0 else (exists_index hx).choose

theorem theta_eq {x : K q} (hx : x ≠ 0) : theta x = zeta ^ (kappa x).val := by
  rw [kappa, dif_neg hx]
  exact (exists_index hx).choose_spec

theorem kappa_eq {x : K q} (hx : x ≠ 0) {j : ZMod 8} (h : theta x = zeta ^ j.val) :
    kappa x = j :=
  ZMod.val_injective 8
    (zeta_primitive.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((theta_eq hx).symm.trans h))

theorem zeta_pow_val_add (a b : ZMod 8) :
    (zeta : K q) ^ (a + b).val = zeta ^ a.val * zeta ^ b.val := by
  rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ zeta_pow_eight]

theorem kappa_mul {x y : K q} (hx : x ≠ 0) (hy : y ≠ 0) :
    kappa (x * y) = kappa x + kappa y :=
  kappa_eq (mul_ne_zero hx hy) (by rw [theta_mul, theta_eq hx, theta_eq hy, zeta_pow_val_add])

omit hq in
theorem smul_ne_zero_of_chi {t : ZMod q} (ht : χ t = 1) {x : K q} (hx : x ≠ 0) : t • x ≠ 0 :=
  smul_ne_zero (ne_zero_of_chi_eq_one ht) hx

theorem kappa_smul {t : ZMod q} (ht : χ t = 1) {x : K q} (hx : x ≠ 0) :
    kappa (t • x) = kappa x :=
  kappa_eq (smul_ne_zero_of_chi ht hx) (by rw [theta_smul ht, theta_eq hx])

theorem kappa_neg {x : K q} (hx : x ≠ 0) : kappa (-x) = kappa x + 4 := by
  refine kappa_eq (neg_ne_zero.mpr hx) ?_
  rw [theta_neg, theta_eq hx, zeta_pow_val_add, show ((4 : ZMod 8)).val = 4 by rfl,
    zeta_pow_four]
  ring

theorem kappa_smul_neg {t : ZMod q} (ht : χ t = -1) {x : K q} (hx : x ≠ 0) :
    kappa (t • x) = kappa x + 4 := by
  have h' : χ (-t) = 1 := by rw [chi_neg mod_four, ht]; norm_num
  rw [show t • x = -((-t) • x) by simp, kappa_neg (smul_ne_zero_of_chi h' hx), kappa_smul h' hx]

omit hq in
theorem gen_ne_zero : (gen : K q) ≠ 0 := by
  intro h
  have h2 := congrArg QuadraticAlgebra.re h
  simp [gen] at h2

theorem kappa_gen : kappa (gen : K q) = 1 :=
  kappa_eq gen_ne_zero (by rw [show ((1 : ZMod 8)).val = 1 by rfl, pow_one]; rfl)

/-- The octic class with index `j`. -/
noncomputable def cls (j : ZMod 8) : Finset (K q) := univ.filter fun x => x ≠ 0 ∧ kappa x = j

theorem mem_cls {j : ZMod 8} {x : K q} : x ∈ cls j ↔ x ≠ 0 ∧ kappa x = j := by
  simp [cls]

theorem mul_mem_cls {a : K q} (ha : a ≠ 0) (j : ZMod 8) (x : K q) :
    x ∈ cls j ↔ a * x ∈ cls (j + kappa a) := by
  rw [mem_cls, mem_cls]
  by_cases hx : x = 0
  · simp [hx]
  · rw [kappa_mul ha hx, add_comm, add_left_inj]
    simp [hx, ha]

theorem neg_mem_cls (j : ZMod 8) (x : K q) : x ∈ cls j ↔ -x ∈ cls (j + 4) := by
  rw [mem_cls, mem_cls]
  by_cases hx : x = 0
  · simp [hx]
  · rw [kappa_neg hx, add_left_inj]
    simp [hx]

/-- Sums over all classes are sums over the nonzero elements. -/
theorem sum_cls (f : K q → ℤ) : ∑ j, ∑ x ∈ cls j, f x = ∑ x ∈ univ.filter (fun x : K q => x ≠ 0), f x := by
  rw [← sum_fiberwise (univ.filter fun x : K q => x ≠ 0) kappa f]
  refine sum_congr rfl fun j _ => sum_congr ?_ fun _ _ => rfl
  ext x
  simp [cls]

omit hq in
theorem card_nonzero : (univ.filter fun x : K q => x ≠ 0).card = q ^ 2 - 1 := by
  rw [filter_ne' univ (0 : K q), card_erase_of_mem (mem_univ _), card_univ, card_K]

theorem card_cls_add (j : ZMod 8) {a : K q} (ha : a ≠ 0) :
    (cls (j + kappa a) : Finset (K q)).card = (cls j : Finset (K q)).card :=
  (card_equiv (Equiv.mulLeft₀ a ha) fun x => by
    simpa using mul_mem_cls ha j x).symm

/-- Every octic class has `(q² - 1) / 8` elements. -/
theorem card_cls (j : ZMod 8) : (cls j : Finset (K q)).card = E q := by
  have step : ∀ n : ℕ, (cls (n : ZMod 8) : Finset (K q)).card = (cls 0 : Finset (K q)).card := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← ih]
      have h := card_cls_add (n : ZMod 8) (gen_ne_zero (q := q))
      rwa [kappa_gen] at h
  have all : ∀ j : ZMod 8, (cls j : Finset (K q)).card = (cls 0 : Finset (K q)).card := by
    intro j
    rw [← ZMod.natCast_zmod_val j]
    exact step _
  have total := sum_cls (q := q) fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one, card_nonzero] at total
  have same : ∑ j : ZMod 8, ((cls j : Finset (K q)).card : ℤ) =
      ∑ _j : ZMod 8, ((cls 0 : Finset (K q)).card : ℤ) :=
    sum_congr rfl fun j _ => by rw [all j]
  rw [same] at total
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at total
  have e := eight_mul_E (q := q)
  rw [all j]
  have t2 : 8 * (cls (0 : ZMod 8) : Finset (K q)).card = q ^ 2 - 1 := by
    exact_mod_cast total
  omega

/-- The determinant form on `K = F_q × F_q`. -/
def det (x z : K q) : ZMod q := x.re * z.im - x.im * z.re

omit hq in
theorem det_mul (a x z : K q) : det (a * x) (a * z) = norm a * det x z := by
  simp only [det, re_mul, im_mul, norm_def]
  ring

omit hq in
theorem det_smul_left (t : ZMod q) (x z : K q) : det (t • x) z = t * det x z := by
  simp only [det, re_smul, im_smul, smul_eq_mul]
  ring

omit hq in
theorem det_smul_right (t : ZMod q) (x z : K q) : det x (t • z) = t * det x z := by
  simp only [det, re_smul, im_smul, smul_eq_mul]
  ring

omit hq in
theorem det_self (x : K q) : det x x = 0 := by
  simp only [det]
  ring

omit hq in
theorem det_swap (x z : K q) : det z x = -det x z := by
  simp only [det]
  ring

omit hq in
theorem det_neg_left (x z : K q) : det (-x) z = -det x z := by
  simp only [det, re_neg, im_neg]
  ring

/-- The functional `det (·, z)`. -/
def detL (z : K q) : K q →ₗ[ZMod q] ZMod q where
  toFun x := det x z
  map_add' x y := by
    simp only [det, re_add, im_add]
    ring
  map_smul' t x := by
    simp only [det_smul_left, RingHom.id_apply, smul_eq_mul]

omit hq in
@[simp] theorem detL_apply (z x : K q) : detL z x = det x z := rfl

omit hq in
/-- The kernel of `det (·, z)` is the line through `z`. -/
theorem eq_smul_of_det_eq_zero {x z : K q} (hz : z ≠ 0) (h : det x z = 0) :
    ∃ c : ZMod q, x = c • z := by
  rw [det] at h
  by_cases hre : z.re = 0
  · have him : z.im ≠ 0 := by
      intro him
      exact hz (by ext <;> simp [hre, him])
    refine ⟨x.im / z.im, ?_⟩
    rw [hre, mul_zero, sub_zero] at h
    have xre : x.re = 0 := by
      rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h him
    ext
    · simp [xre, hre]
    · simp only [im_smul, smul_eq_mul]
      field_simp
  · refine ⟨x.re / z.re, ?_⟩
    ext
    · simp only [re_smul, smul_eq_mul]
      field_simp
    · simp only [im_smul, smul_eq_mul]
      field_simp
      linear_combination -h

/-- For independent `x`, `y` the pair of functionals is a bijection onto `F_q × F_q`. -/
def detEquiv (x y : K q) (h : det x y ≠ 0) : K q ≃ ZMod q × ZMod q where
  toFun z := (det x z, det y z)
  invFun p := (det x y)⁻¹ • (p.1 • y - p.2 • x)
  left_inv z := by
    ext
    · simp only [re_smul, re_sub, smul_eq_mul]
      rw [inv_mul_eq_iff_eq_mul₀ h]
      simp only [det]
      ring
    · simp only [im_smul, im_sub, smul_eq_mul]
      rw [inv_mul_eq_iff_eq_mul₀ h]
      simp only [det]
      ring
  right_inv p := by
    refine Prod.ext ?_ ?_
    · simp only [det_smul_right]
      rw [inv_mul_eq_iff_eq_mul₀ h]
      simp only [det, re_smul, re_sub, im_smul, im_sub, smul_eq_mul]
      ring
    · simp only [det_smul_right]
      rw [inv_mul_eq_iff_eq_mul₀ h]
      simp only [det, re_smul, re_sub, im_smul, im_sub, smul_eq_mul]
      ring

/-- Lemma 6 of the blueprint: orthogonality for independent directions. -/
theorem sum_chi_det_mul {x y : K q} (h : det x y ≠ 0) :
    ∑ z, (χ (det x z) : ℤ) * χ (det y z) = 0 := by
  rw [Fintype.sum_equiv (detEquiv x y h) (fun z => (χ (det x z) : ℤ) * χ (det y z))
    (fun p => (χ p.1 : ℤ) * χ p.2) fun _ => rfl, Fintype.sum_prod_type, ← sum_mul_sum,
    quadraticChar_sum_zero (ringChar_ne_two mod_four), zero_mul]

/-- The same sum on the diagonal. -/
theorem sum_chi_det_sq {x : K q} (hx : x ≠ 0) :
    ∑ z, (χ (det x z) : ℤ) * χ (det x z) = q * (q - 1) := by
  have h : det x (⟨-x.im, x.re⟩ : K q) ≠ 0 := by
    have n0 : norm x ≠ 0 := fun h => hx (norm_eq_zero_iff_eq_zero.mp h)
    have e : det x (⟨-x.im, x.re⟩ : K q) = norm x := by
      simp only [det, norm_def]
      ring
    rwa [e]
  rw [Fintype.sum_equiv (detEquiv x _ h) (fun z => (χ (det x z) : ℤ) * χ (det x z))
    (fun p => (χ p.1 : ℤ) * χ p.1) fun _ => rfl]
  simp only [Fintype.sum_prod_type, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have squares : ∑ s : ZMod q, (χ s : ℤ) * χ s = (q : ℤ) - 1 := by
    have h1 : ∀ s : ZMod q, (χ s : ℤ) * χ s = if s = 0 then 0 else 1 := by
      intro s
      by_cases hs : s = 0
      · simp [hs]
      · rw [if_neg hs, ← sq, quadraticChar_sq_one hs]
    rw [sum_congr rfl fun s _ => h1 s, sum_ite, sum_const_zero, zero_add, sum_const,
      filter_ne' univ (0 : ZMod q), card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    have := (Fact.out : q.Prime).two_le
    simp only [nsmul_eq_mul, mul_one]
    omega
  rw [← mul_sum, squares]

/-- The half-line character sum of the class `j` against `det (·, z)`. -/
noncomputable def W (j : ZMod 8) (z : K q) : ℤ := ∑ x ∈ cls j, (χ (det x z) : ℤ)

theorem W_zero (j : ZMod 8) : W j (0 : K q) = 0 := by
  simp [W, det]

theorem W_mul {a : K q} (ha : a ≠ 0) (j : ZMod 8) (z : K q) :
    W (j + kappa a) (a * z) = χ (norm a) * W j z := by
  rw [W, W, mul_sum]
  refine (sum_equiv (Equiv.mulLeft₀ a ha) (fun x => by simpa using mul_mem_cls ha j x) ?_).symm
  intro x _
  change (χ (norm a) : ℤ) * χ (det x z) = χ (det (a * x) (a * z))
  rw [det_mul, map_mul]

theorem W_add_four (j : ZMod 8) (z : K q) : W (j + 4) z = -W j z := by
  rw [W, W, ← sum_neg_distrib]
  refine (sum_equiv (Equiv.neg (K q)) (fun x => by simpa using neg_mem_cls j x) ?_).symm
  intro x _
  rw [Equiv.neg_apply, det_neg_left, chi_neg mod_four]

/-- The correlation of the eight sums at shift `d`. -/
noncomputable def R (d : ZMod 8) (z : K q) : ℤ := ∑ j, W j z * W (j + d) z

theorem R_zero (d : ZMod 8) : R d (0 : K q) = 0 := by
  simp [R, W_zero]

theorem R_mul {a : K q} (ha : a ≠ 0) (d : ZMod 8) (z : K q) : R d (a * z) = R d z := by
  have n0 : norm a ≠ 0 := fun h => ha (norm_eq_zero_iff_eq_zero.mp h)
  rw [R, R]
  symm
  refine Fintype.sum_equiv (Equiv.addRight (kappa a)) _ _ fun j => ?_
  rw [Equiv.coe_addRight, W_mul ha, add_right_comm, W_mul ha]
  have one : (χ (norm a) : ℤ) * χ (norm a) = 1 := by rw [← sq, quadraticChar_sq_one n0]
  linear_combination (-(W j z * W (j + d) z)) * one

/-- Lemma 7 of the blueprint: the correlation is constant away from the origin. -/
theorem R_eq_one (d : ZMod 8) {z : K q} (hz : z ≠ 0) : R d z = R d (1 : K q) := by
  have h := R_mul hz d 1
  rwa [mul_one] at h

theorem sum_R (d : ZMod 8) : ∑ z : K q, R d z = ((q : ℤ) ^ 2 - 1) * R d (1 : K q) := by
  have h : ∀ z : K q, R d z = if z = 0 then 0 else R d (1 : K q) := by
    intro z
    by_cases hz : z = 0
    · rw [if_pos hz, hz, R_zero]
    · rw [if_neg hz, R_eq_one d hz]
  rw [sum_congr rfl fun z _ => h z, sum_ite, sum_const_zero, zero_add, sum_const, card_nonzero,
    nsmul_eq_mul]
  have : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (Fact.out : q.Prime).pos
  push_cast [Nat.cast_sub this]
  ring

/-- Exchange of summations: the total correlation as a sum over pairs of class elements. -/
theorem sum_R_eq (d : ZMod 8) : ∑ z : K q, R d z =
    ∑ j, ∑ x ∈ cls j, ∑ y ∈ cls (j + d), ∑ z, (χ (det x z) : ℤ) * χ (det y z) := by
  simp only [R, W, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]

/-- Proportional nonzero vectors have octic indices differing by `0` or `4`. -/
theorem kappa_of_det_eq_zero {x y : K q} (hx : x ≠ 0) (hy : y ≠ 0) (h : det x y = 0) :
    ∃ c : ZMod q, y = c • x ∧
      ((χ c = 1 ∧ kappa y = kappa x) ∨ (χ c = -1 ∧ kappa y = kappa x + 4)) := by
  obtain ⟨c, rfl⟩ := eq_smul_of_det_eq_zero hx (by rw [det_swap, h, neg_zero] : det y x = 0)
  have c0 : c ≠ 0 := by
    rintro rfl
    exact hy (by simp)
  refine ⟨c, rfl, ?_⟩
  rcases quadraticChar_dichotomy c0 with hc | hc
  · exact Or.inl ⟨hc, kappa_smul hc hx⟩
  · exact Or.inr ⟨hc, kappa_smul_neg hc hx⟩

/-- Lemma 8 of the blueprint, adjacent classes. -/
theorem sum_W_adjacent (z : K q) : ∑ j, W j z * W (j + 1) z = 0 := by
  have total : ∑ z : K q, R 1 z = 0 := by
    rw [sum_R_eq]
    refine sum_eq_zero fun j _ => sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
    obtain ⟨hx0, hxj⟩ := mem_cls.mp hx
    obtain ⟨hy0, hyj⟩ := mem_cls.mp hy
    apply sum_chi_det_mul
    intro h
    obtain ⟨c, -, hc | hc⟩ := kappa_of_det_eq_zero hx0 hy0 h
    · rw [hc.2, hxj] at hyj
      exact absurd (left_eq_add.mp hyj) (by decide)
    · rw [hc.2, hxj] at hyj
      exact absurd (add_left_cancel hyj) (by decide)
  rw [sum_R] at total
  have q1 : ((q : ℤ) ^ 2 - 1) ≠ 0 := by
    have := (Fact.out : q.Prime).two_le
    nlinarith
  have one : R 1 (1 : K q) = 0 := by
    rcases mul_eq_zero.mp total with h | h
    · exact absurd h q1
    · exact h
  by_cases hz : z = 0
  · rw [hz]
    exact R_zero 1
  · exact (R_eq_one 1 hz).trans one

/-- Lemma 8 of the blueprint, squares. This contains the identity quoted from [16]. -/
theorem sum_W_sq {z : K q} (hz : z ≠ 0) :
    ∑ j, W j z * W j z = ((q - 1) / 2 : ℕ) * ((q : ℤ) * (q - 1)) := by
  have inner : ∀ j : ZMod 8, ∀ x ∈ (cls j : Finset (K q)),
      ∑ y ∈ cls (j + 0), ∑ z, (χ (det x z) : ℤ) * χ (det y z) =
        (half q : ℤ) * ((q : ℤ) * (q - 1)) := by
    intro j x hx
    obtain ⟨hx0, hxj⟩ := mem_cls.mp hx
    rw [add_zero, ← sum_filter_add_sum_filter_not (cls j) fun y => det x y = 0]
    have off : ∑ y ∈ (cls j).filter (fun y => ¬det x y = 0),
        ∑ z, (χ (det x z) : ℤ) * χ (det y z) = 0 :=
      sum_eq_zero fun y hy => sum_chi_det_mul (mem_filter.mp hy).2
    have image : (cls j).filter (fun y => det x y = 0) =
        (univ.filter fun t : ZMod q => χ t = 1).image fun t => t • x := by
      ext y
      simp only [mem_filter, mem_image, mem_univ, true_and, mem_cls]
      constructor
      · rintro ⟨⟨hy0, hyj⟩, hdet⟩
        obtain ⟨c, rfl, hc | hc⟩ := kappa_of_det_eq_zero hx0 hy0 hdet
        · exact ⟨c, hc.1, rfl⟩
        · rw [hc.2, hxj] at hyj
          exact absurd (add_eq_left.mp hyj) (by decide)
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨smul_ne_zero_of_chi ht hx0, by rw [kappa_smul ht hx0, hxj]⟩,
          by rw [det_smul_right, det_self, mul_zero]⟩
    rw [off, add_zero, image, sum_image fun a _ b _ h => smul_left_injective (ZMod q) hx0 h]
    have each : ∀ t ∈ univ.filter (fun t : ZMod q => χ t = 1),
        ∑ z, (χ (det x z) : ℤ) * χ (det (t • x) z) = (q : ℤ) * (q - 1) := by
      intro t ht
      rw [← sum_chi_det_sq hx0]
      refine sum_congr rfl fun z _ => ?_
      rw [det_smul_left, map_mul, (mem_filter.mp ht).2, one_mul]
    rw [sum_congr rfl each, sum_const, nsmul_eq_mul, half]
  have total : ∑ z : K q, R 0 z =
      ((q : ℤ) ^ 2 - 1) * ((half q : ℤ) * ((q : ℤ) * (q - 1))) := by
    rw [sum_R_eq, sum_congr rfl fun j _ => sum_congr rfl fun x hx => inner j x hx, sum_cls,
      sum_const, card_nonzero, nsmul_eq_mul]
    have : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (Fact.out : q.Prime).pos
    push_cast [Nat.cast_sub this]
    ring
  rw [sum_R] at total
  have q1 : ((q : ℤ) ^ 2 - 1) ≠ 0 := by
    have := (Fact.out : q.Prime).two_le
    nlinarith
  have one := mul_left_cancel₀ q1 total
  have at_z := R_eq_one 0 hz
  rw [R, one] at at_z
  simp only [add_zero] at at_z
  rw [at_z, half_eq mod_four]

#print axioms card_cls
#print axioms W_add_four
#print axioms sum_W_adjacent
#print axioms sum_W_sq
end HadamardXiaOctic
