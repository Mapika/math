import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.Tactic

/-!
# Normalization of the primitive-element sieve

In the multiplicative group of a prime field, the total weight obtained by
assigning each generator the reciprocal of the generator density is the group
order. If the prime is one modulo eight, no generator is the field element two.
-/

namespace HadamardPrimitiveMass

open scoped BigOperators

private theorem totient_weight (n : ℕ) :
    (n.totient : ℂ) * (∏ p ∈ n.primeFactors, (p : ℂ) / ((p-1 : ℕ) : ℂ)) = n := by
  have hden : (∏ p ∈ n.primeFactors, ((p-1 : ℕ) : ℂ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    exact_mod_cast Nat.sub_ne_zero_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  rw [Finset.prod_div_distrib, ← mul_div_assoc, div_eq_iff hden]
  simpa only [Nat.cast_mul, Nat.cast_prod] using
    congrArg (fun t : ℕ => (t : ℂ)) (Nat.totient_mul_prod_primeFactors n)

/-- The normalized primitive-element indicator has total mass `ℓ-1`. -/
theorem mass {ℓ : ℕ} [Fact ℓ.Prime] :
    (∑ u : (ZMod ℓ)ˣ, if orderOf u = ℓ-1 then
      ∏ p ∈ (ℓ-1).primeFactors, (p : ℂ) / ((p-1 : ℕ) : ℂ) else 0) = ((ℓ-1 : ℕ) : ℂ) := by
  classical
  have hc := IsCyclic.card_orderOf_eq_totient (α := (ZMod ℓ)ˣ) (d := ℓ-1)
    (by rw [ZMod.card_units])
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hc]
  exact totient_weight _

/-- In characteristic one modulo eight, the shift of a generator by two is nonzero. -/
theorem two_sub_ne_zero {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ % 8 = 1)
    (u : (ZMod ℓ)ˣ) (hu : orderOf u = ℓ-1) : 2-(u : ZMod ℓ) ≠ 0 := by
  intro hz
  have hp := (Fact.out : ℓ.Prime).two_le
  have hs : IsSquare (2 : ZMod ℓ) := by simp [FiniteField.isSquare_two_iff, hℓ]
  rw [sub_eq_zero.mp hz] at hs
  have hpow := (FiniteField.isSquare_iff (F := ZMod ℓ)
    (by rw [ZMod.ringChar_zmod_n]; omega) u.ne_zero).mp hs
  have he : u^(ℓ/2) = 1 := Units.ext (by simpa using hpow)
  have hd := orderOf_dvd_of_pow_eq_one he
  rw [hu] at hd
  have := Nat.le_of_dvd (by omega : 0 < ℓ/2) hd
  omega

#print axioms mass
#print axioms two_sub_ne_zero

end HadamardPrimitiveMass
