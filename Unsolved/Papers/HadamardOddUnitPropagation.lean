import Unsolved.Papers.HadamardCoprimeSteps
import Unsolved.Papers.HadamardModularSeeds
import Unsolved.Papers.HadamardSemigroup

/-!
# Propagating a modular Hadamard seed at an odd composite modulus

At an odd modulus, CRT allows the Paley primes to be prescribed modulo the
modulus independently of their signs modulo four. Two character-block
increments coprime after division by four times the modulus propagate a
single seed. For order zero modulo four, an ordinary Paley matrix supplies
that seed whenever the predecessor is a unit.
-/

namespace HadamardOddUnitPropagation

open HadamardModular

private theorem coprime_four {m : ℕ} (hm : Odd m) : (4:ℕ).Coprime m :=
  Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_two_left.mpr hm, Nat.coprime_two_left.mpr hm⟩

/-- The specified unit has arbitrarily large prime representatives which
are in a specified unit class modulo four. -/
theorem prime_mod_four {m : ℕ} (hm : Odd m) (u : (ZMod m)ˣ) {j : ℕ} (hj : j.Coprime 4) (bound : ℕ) :
    ∃ p > bound, p.Prime ∧ p ≡ j [MOD 4] ∧ (p : ZMod m) = u := by
  have hmpos : 0<m := by obtain ⟨j,hj⟩ := hm; omega
  let : NeZero m := ⟨hmpos.ne'⟩
  let a := Nat.chineseRemainder (coprime_four hm) j (u : ZMod m).val
  have h4 : (a : ℕ).Coprime 4 := a.property.1.gcd_eq.trans hj
  have hu : (a : ℕ).Coprime m := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr a.property.2, ZMod.natCast_zmod_val]
    exact u.isUnit
  obtain ⟨p, hpgt, hp, hr⟩ := Nat.forall_exists_prime_gt_and_modEq bound
    (by positivity : 4*m ≠ 0) (h4.mul_right hu)
  refine ⟨p,hpgt,hp,((hr.of_mul_right m).trans a.property.1 : p ≡ j [MOD 4]), ?_⟩
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((hr.of_mul_left 4).trans a.property.2)

theorem prime_three {m : ℕ} (hm : Odd m) (u : (ZMod m)ˣ) (bound : ℕ) :
    ∃ p > bound, p.Prime ∧ p%4=3 ∧ (p : ZMod m) = u :=
  prime_mod_four hm u (by decide : Nat.Coprime 3 4) bound

private theorem advance {m seed p q a : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p%4=3) (hq4 : q%4=3) (hpq : p*q=1+(4*m)*a)
    (hqu : (q:ZMod m)=(seed:ZMod m)-1)
    (n : ℕ) (hn : n ≡ seed [MOD 4*m]) (H : HasMH m n) : HasMH m (n+(4*m)*a) := by
  cases n with
  | zero => exact base_zero _ (by simp)
  | succ n =>
    have hn' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hn.of_mul_left 4)
    have hr : (n:ZMod m)=q := by
      rw [hqu, ← hn']
      simp
    have hpair : (p:ZMod m)*q=1 := by rw [← Nat.cast_mul, hpq]; simp
    have step := prime_character_step m p q hp4 hq4 hpair H hr
    convert step using 1; omega

/-- A given seed with unit predecessor supplies all sufficiently large
orders congruent to it modulo four times the odd modulus. -/
theorem eventually_seed {m seed : ℕ} (hm : Odd m) (hu : IsUnit ((seed:ZMod m)-1))
    (H : HasMH m seed) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → n ≡ seed [MOD 4*m] → HasMH m n := by
  have hmpos : 0<m := by obtain ⟨j,hj⟩ := hm; omega
  let C := 4*m
  obtain ⟨p,hlarge,hp,hp4,hpu⟩ := prime_three hm hu.unit⁻¹ (C*(C+1))
  obtain ⟨q,Q,a,b,hq,hQ,hqa,hQb,_,_,hab⟩ := HadamardCoprimeSteps.coprime_increments
    (by dsimp [C]; positivity : 0<C) (show Even C from ⟨2*m, by dsimp [C]; omega⟩) hp hlarge
  have residues (z k : ℕ) (hprod : p*z=1+C*k) : z%4=3 ∧ (z:ZMod m)=(seed:ZMod m)-1 := by
    have hmod : p*z ≡ 1 [MOD C] := by simp [hprod,Nat.ModEq]
    have hfour : (p%4*(z%4))%4=1 := by
      rw [← Nat.mul_mod]
      exact hmod.of_mul_right m
    have hfield : (p:ZMod m)*z=1 := by rw [← Nat.cast_mul, hprod]; simp [C]
    rw [hp4] at hfour
    refine ⟨by omega, ?_⟩
    rw [hpu] at hfield
    simpa [← mul_assoc, hu.unit_spec] using congrArg ((hu.unit:ZMod m) * ·) hfield
  obtain ⟨hq4,hqu⟩ := residues q a hqa
  obtain ⟨hQ4,hQu⟩ := residues Q b hQb
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : Fact Q.Prime := ⟨hQ⟩
  exact ⟨_, HadamardSemigroup.coprime_steps (by positivity) hab (Nat.ModEq.refl seed) H
    (advance hp4 hq4 hqa hqu) (advance hp4 hQ4 hQb hQu)⟩

/-- A Paley seed of the required residue class at any odd modulus. -/
theorem paley_seed {m n : ℕ} (hm : Odd m) (h4 : 4∣n) (hu : IsUnit ((n:ZMod m)-1)) :
    ∃ seed : ℕ, seed ≡ n [MOD 4*m] ∧ HasMH m seed := by
  obtain ⟨q,_,hq,hq4,hr⟩ := prime_three hm hu.unit 0
  let : Fact q.Prime := ⟨hq⟩
  refine ⟨q+1, (Nat.modEq_and_modEq_iff_modEq_mul (coprime_four hm)).mp ⟨?_,?_⟩,
    paley q hq4⟩
  · change (q+1)%4=n%4
    omega
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_add_one, hr, hu.unit_spec]
    ring

/-- One threshold suffices for every unit-predecessor residue that contains
a seed. The seed can depend on the residue. -/
theorem uniform_seed_threshold {m : ℕ} (hm : Odd m) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsUnit ((n:ZMod m)-1) →
      (∃ s : ℕ, s ≡ n [MOD 4*m] ∧ HasMH m s) → HasMH m n := by
  have hmpos : 0<m := by obtain ⟨j,hj⟩ := hm; omega
  let allowed (r : Fin (4*m)) := ∃ s : ℕ, s ≡ r.val [MOD 4*m] ∧
    IsUnit ((s:ZMod m)-1) ∧ HasMH m s
  obtain ⟨N,hN⟩ := HadamardSemigroup.finite_class_threshold (by positivity : 0<4*m) allowed
    (fun r ⟨s,hs,hu,H⟩ => by
      obtain ⟨N,hN⟩ := eventually_seed hm hu H
      exact ⟨N,fun n hn hr => hN n hn (hr.trans hs.symm)⟩)
  refine ⟨N,fun n hn hu ⟨s,hs,H⟩ => hN n hn ⟨s,?_,?_,H⟩⟩
  · simpa [Nat.ModEq] using hs
  · rwa [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (hs.of_mul_left 4)]

#print axioms uniform_seed_threshold
#print axioms eventually_seed
#print axioms paley_seed

end HadamardOddUnitPropagation
