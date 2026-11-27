import Unsolved.Papers.HadamardShiftedJacobi
import Unsolved.Papers.HadamardPrimitiveBound
import Unsolved.Papers.HadamardPrimitiveProjectiveSeed
import Unsolved.Papers.HadamardPrimitiveMass
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# A primitive element with a prescribed quadratic shift

Each prime divisor of the order of the unit group contributes a local character
sieve. Its trivial Fourier coefficient is one, and its remaining coefficients have
total absolute value one. Multiplying the local sieves retains precisely the
primitive elements.
-/

namespace HadamardPrimitiveRoot

open scoped BigOperators

/-- Fourier expansion of one prime-divisor factor of the generator indicator. -/
noncomputable def localFactor (p : ℕ) (z : ℂ) : ℂ :=
  1 - (∑ j ∈ Finset.range (p-1), z^(j+1)) / (p-1 : ℕ)

private theorem localFactor_eq {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : z^p=1) :
    localFactor p z = if z=1 then 0 else (p : ℂ)/(p-1 : ℕ) := by
  have h₁ : 0 < p-1 := by have := hp.two_le; omega
  have hn : ((p-1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  have hs : p-1+1=p := by omega
  by_cases he : z=1
  · simp [localFactor, he, hn]
  · rw [if_neg he]
    have he' : z-1 ≠ 0 := sub_ne_zero.mpr he
    have hsum : ∑ j ∈ Finset.range p, z^j=0 := by
      apply (mul_eq_zero.mp ?_).resolve_right he'
      rw [geom_sum_mul, hz, sub_self]
    rw [← hs, Finset.sum_range_succ'] at hsum
    simp only [pow_zero] at hsum
    unfold localFactor
    field_simp
    have hh : ((p-1:ℕ):ℂ)+1=p := by exact_mod_cast hs
    linear_combination hh - hsum

private noncomputable def twistSum {ℓ : ℕ} [Fact ℓ.Prime]
    (a : (ZMod ℓ)ˣ → ℂ) (ψ : MulChar (ZMod ℓ) ℂ) : ℂ :=
  ∑ u : (ZMod ℓ)ˣ, ψ (u : ZMod ℓ) * a u

private theorem twist_insert {ℓ : ℕ} [Fact ℓ.Prime]
    (a : (ZMod ℓ)ˣ → ℂ) (ψ σ : MulChar (ZMod ℓ) ℂ) (p : ℕ) :
    twistSum (fun u => a u * localFactor p (σ (u : ZMod ℓ))) ψ =
      twistSum a ψ -
        (∑ j ∈ Finset.range (p-1), twistSum a (ψ * σ^(j+1))) / (p-1 : ℕ) := by
  classical
  unfold twistSum localFactor
  rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  simp only [MulChar.mul_apply, MulChar.pow_apply_coe]
  rw [show (∑ j ∈ Finset.range (p-1), ψ (u : ZMod ℓ) * σ (u : ZMod ℓ)^(j+1) * a u) =
      ψ (u : ZMod ℓ) * a u * ∑ j ∈ Finset.range (p-1), σ (u : ZMod ℓ)^(j+1) by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring]
  ring

/-- A uniform bound for character twists grows by at most two per prime sieve factor. -/
theorem norm_sieved_twists {ℓ : ℕ} [Fact ℓ.Prime]
    (a : (ZMod ℓ)ˣ → ℂ) (σ : ℕ → MulChar (ZMod ℓ) ℂ) (B : ℝ)
    (hB : ∀ ψ : MulChar (ZMod ℓ) ℂ, ‖∑ u : (ZMod ℓ)ˣ, ψ (u : ZMod ℓ) * a u‖ ≤ B)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (ψ : MulChar (ZMod ℓ) ℂ) :
    ‖∑ u : (ZMod ℓ)ˣ, ψ (u : ZMod ℓ) *
      (a u * ∏ p ∈ s, localFactor p (σ p (u : ZMod ℓ)))‖ ≤ 2^s.card * B := by
  classical
  induction s using Finset.induction_on generalizing ψ with
  | empty => simpa using hB ψ
  | @insert p s hps ih =>
    have hp := hs p (by simp)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (by simp [hq])
    have hd : 0 < p-1 := by have := hp.two_le; omega
    let a' := fun u : (ZMod ℓ)ˣ => a u * ∏ q ∈ s, localFactor q (σ q (u : ZMod ℓ))
    have hb (η : MulChar (ZMod ℓ) ℂ) : ‖twistSum a' η‖ ≤ 2^s.card * B := ih hs' η
    simp only [Finset.prod_insert hps, Finset.card_insert_of_notMem hps]
    have hr : ∀ u : (ZMod ℓ)ˣ, a u * (localFactor p (σ p (u : ZMod ℓ)) *
        ∏ q ∈ s, localFactor q (σ q (u : ZMod ℓ))) =
          a' u * localFactor p (σ p (u : ZMod ℓ)) := by intro u; dsimp [a']; ring
    simp_rw [hr]
    change ‖twistSum _ _‖ ≤ _
    rw [twist_insert]
    refine (norm_sub_le _ _).trans ?_
    have hsum : ‖∑ j ∈ Finset.range (p-1), twistSum a' (ψ * σ p^(j+1))‖ ≤
        ((p-1:ℕ):ℝ) * (2^s.card * B) := by
      refine (norm_sum_le _ _).trans ?_
      exact (Finset.sum_le_sum (fun j _ => hb (ψ * σ p^(j+1)))).trans_eq (by simp)
    rw [norm_div, Complex.norm_natCast]
    have hn : (0:ℝ)<(p-1:ℕ) := by exact_mod_cast hd
    have hm := (div_le_iff₀ hn).mpr (hsum.trans_eq (mul_comm ..))
    rw [pow_succ]
    linarith [hb ψ]

private theorem exists_prime_character {ℓ p : ℕ} [Fact ℓ.Prime] (hp : p.Prime)
    (hd : p ∣ ℓ-1) {g : (ZMod ℓ)ˣ} (hg : ∀ u, u ∈ Subgroup.zpowers g) :
    ∃ σ : MulChar (ZMod ℓ) ℂ, IsPrimitiveRoot (σ (g : ZMod ℓ)) p := by
  have hr := Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨ζ,hζ⟩ := hr.isUnit hp.ne_zero
  have hr' : IsPrimitiveRoot (ζ : ℂ) p := hζ.symm ▸ hr
  have hζ' : ζ ∈ rootsOfUnity (Fintype.card (ZMod ℓ)ˣ) ℂ := by
    rw [mem_rootsOfUnity', hr'.pow_eq_one_iff_dvd, ZMod.card_units]; exact hd
  exact ⟨MulChar.ofRootOfUnity hζ' hg, by rw [MulChar.ofRootOfUnity_spec]; exact hr'⟩

private theorem exists_sieve {ℓ : ℕ} [Fact ℓ.Prime] :
    ∃ σ : ℕ → MulChar (ZMod ℓ) ℂ, ∀ u : (ZMod ℓ)ˣ,
      ∏ p ∈ (ℓ-1).primeFactors, localFactor p (σ p (u : ZMod ℓ)) =
        if orderOf u = ℓ-1 then ∏ p ∈ (ℓ-1).primeFactors, ((p:ℂ)/(p-1:ℕ)) else 0 := by
  classical
  have hpos : 0 < ℓ-1 := by have := (Fact.out : ℓ.Prime).two_le; omega
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
  have hgo : orderOf g = ℓ-1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hchar (p : ℕ) (hp : p ∈ (ℓ-1).primeFactors) :
      ∃ σ : MulChar (ZMod ℓ) ℂ, IsPrimitiveRoot (σ (g : ZMod ℓ)) p :=
    exists_prime_character (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1 hg
  let σ (p : ℕ) : MulChar (ZMod ℓ) ℂ := if hp : p ∈ (ℓ-1).primeFactors then
    (hchar p hp).choose else 1
  have hσ (p : ℕ) (hp : p ∈ (ℓ-1).primeFactors) : IsPrimitiveRoot (σ p (g : ZMod ℓ)) p := by
    simpa only [σ, dif_pos hp] using (hchar p hp).choose_spec
  refine ⟨σ, fun u => ?_⟩
  obtain ⟨k,rfl : g^k=u⟩ := mem_powers_iff_mem_zpowers.mpr (hg u)
  have he (p : ℕ) (hp : p ∈ (ℓ-1).primeFactors) :
      localFactor p (σ p (↑(g^k) : ZMod ℓ)) =
        if ¬ p ∣ k then ((p : ℂ)/(p-1 : ℕ)) else 0 := by
    have hz := hσ p hp
    rw [Units.val_pow_eq_pow_val, map_pow, localFactor_eq (Nat.mem_primeFactors.mp hp).1
      (by rw [pow_right_comm, hz.pow_eq_one, one_pow])]
    simp only [hz.pow_eq_one_iff_dvd]
    by_cases h : p ∣ k <;> simp [h]
  rw [Finset.prod_congr rfl he, Finset.prod_ite_zero]
  have hcop : (∀ p ∈ (ℓ-1).primeFactors, ¬p ∣ k) ↔ (ℓ-1).Coprime k := by
    constructor
    · intro h
      by_contra hn
      obtain ⟨p,hp,hn,hk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      exact h p (Nat.mem_primeFactors.mpr ⟨hp,hn,hpos.ne'⟩) hk
    · intro h p hp hk
      obtain ⟨hp',hn,_⟩ := Nat.mem_primeFactors.mp hp
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp',hn,hk⟩) h
  simp only [hcop, orderOf_pow, hgo, Nat.div_eq_self, hpos.ne', false_or, Nat.coprime_iff_gcd_eq_one]

/-- For a prime one modulo eight, some primitive residue has a nonzero square
difference from two. This is the primitive-element input for the nonsquare
even-order modular Hadamard seed. -/
private theorem shift_of_bound {ℓ : ℕ} [Fact ℓ.Prime] (hneq : ℓ≠2)
    (hnz : ∀ u : (ZMod ℓ)ˣ, orderOf u=ℓ-1 → 2-(u:ZMod ℓ)≠0)
    (hpow : 4^(ℓ-1).primeFactors.card < ℓ-1) :
    ∃ c : (ZMod ℓ)ˣ, orderOf c = ℓ-1 ∧ IsSquare (2 - (c : ZMod ℓ)) ∧
      2 - (c : ZMod ℓ) ≠ 0 := by
  classical
  have hl := (Fact.out : ℓ.Prime).two_le
  let a (u : (ZMod ℓ)ˣ) := HadamardShiftedJacobi.quad ℓ (2 - (u : ZMod ℓ))
  obtain ⟨σ,hσ⟩ := exists_sieve (ℓ:=ℓ)
  have hbound := norm_sieved_twists a σ (Real.sqrt ℓ)
    (HadamardShiftedJacobi.norm_sum_le hneq) (ℓ-1).primeFactors
    (fun _ h => Nat.prime_of_mem_primeFactors h) 1
  by_contra hn
  have ha (u : (ZMod ℓ)ˣ) (hu : orderOf u = ℓ-1) : a u = -1 := by
    have hns : ¬IsSquare (2-(u:ZMod ℓ)) := fun h => hn ⟨u,hu,h,hnz u hu⟩
    change ((quadraticChar (ZMod ℓ) (2 - (u : ZMod ℓ)) : ℤ) : ℂ) = -1
    exact_mod_cast (quadraticChar_neg_one_iff_not_isSquare.mpr hns)
  have heq : (∑ u : (ZMod ℓ)ˣ, (1 : MulChar (ZMod ℓ) ℂ) (u:ZMod ℓ) *
      (a u * ∏ p ∈ (ℓ-1).primeFactors, localFactor p (σ p (u:ZMod ℓ)))) =
      -((ℓ-1:ℕ):ℂ) := by
    rw [← HadamardPrimitiveMass.mass (ℓ:=ℓ), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [hσ, MulChar.one_apply u.isUnit, one_mul]
    by_cases hu : orderOf u=ℓ-1
    · simp [hu,ha u hu]
    · simp [hu]
  rw [heq,norm_neg,Complex.norm_natCast] at hbound
  have hstrict := HadamardPrimitiveBound.mul_sqrt_lt_of_four_pow hpow
  have he : ((ℓ-1:ℕ):ℝ)+1=ℓ := by exact_mod_cast (show ℓ-1+1=ℓ by omega)
  rw [he] at hstrict
  exact (not_lt_of_ge hbound) hstrict

theorem exists_primitive_square_shift {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ % 8 = 1) :
    ∃ c : (ZMod ℓ)ˣ, orderOf c = ℓ-1 ∧ IsSquare (2 - (c : ZMod ℓ)) ∧
      2 - (c : ZMod ℓ) ≠ 0 := by
  have hp := (Fact.out : ℓ.Prime).two_le
  exact shift_of_bound (by omega) (HadamardPrimitiveMass.two_sub_ne_zero hℓ)
    (HadamardPrimitiveBound.four_pow_omega_lt (by omega) (by omega))

private theorem small_seven : (2-5:ZMod 7)=2*2 ∧ (2-5:ZMod 7)≠0 := by decide
private theorem small_thirty_one : (2-13:ZMod 31)=12*12 ∧ (2-13:ZMod 31)≠0 := by decide

/-- The general bound leaves two primes in this progression; both admit
explicit generators whose shifts are nonzero squares. -/
theorem shift_seven {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ%8=7) :
    ∃ c : (ZMod ℓ)ˣ, orderOf c=ℓ-1 ∧ IsSquare (2-(c:ZMod ℓ)) ∧ 2-(c:ZMod ℓ)≠0 := by
  by_cases seven : ℓ=7
  · subst ℓ
    let z := ZMod.unitOfCoprime 5 (by decide : (5:ℕ).Coprime 7)
    have ord : orderOf z=6 := by
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide)
      intro p hp dp
      have eq : p=2 ∨ p=3 := by
        have lp := Nat.le_of_dvd (by decide : 0<6) dp
        interval_cases p <;> norm_num at *
      rcases eq with rfl|rfl <;> decide
    exact ⟨z,ord,⟨2,small_seven.1⟩,small_seven.2⟩
  by_cases thirty : ℓ=31
  · subst ℓ
    let z := ZMod.unitOfCoprime 13 (by decide : (13:ℕ).Coprime 31)
    have ord : orderOf z=30 := by
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide)
      intro p hp dp
      have eq : p=2 ∨ p=3 ∨ p=5 := by
        have lp := Nat.le_of_dvd (by decide : 0<30) dp
        interval_cases p <;> norm_num at *
      rcases eq with rfl|rfl|rfl <;> decide
    exact ⟨z,ord,⟨12,small_thirty_one.1⟩,small_thirty_one.2⟩
  have hp := (Fact.out : ℓ.Prime)
  have ht := hp.two_le
  apply shift_of_bound (by omega)
  · intro u hu eq
    have hs : IsSquare (2:ZMod ℓ) := (ZMod.exists_sq_eq_two_iff (by omega : ℓ≠2)).mpr (Or.inr hℓ)
    rw [sub_eq_zero.mp eq] at hs
    exact HadamardPrimitiveProjectiveSeed.primitive_nonsquare (by omega) u hu hs
  · by_cases big : 257<ℓ
    · exact HadamardPrimitiveBound.four_pow_omega_large (by omega)
    have finite : ∀ z : Fin 258, (z:ℕ).Prime → (z:ℕ)%8=7 → (z:ℕ)≠7 → (z:ℕ)≠31 →
        4^((z:ℕ)-1).primeFactors.card < (z:ℕ)-1 := by decide +kernel
    exact finite ⟨ℓ,by omega⟩ hp hℓ seven thirty

#print axioms shift_seven
#print axioms norm_sieved_twists
#print axioms exists_primitive_square_shift

end HadamardPrimitiveRoot
