import Unsolved.Papers.HadamardModularSeeds
import Unsolved.Papers.HadamardSemigroup
import Unsolved.Papers.HadamardCoprimeSteps
import Unsolved.Papers.HadamardResidueOne

/-!
# Propagation from a single seed at a prime modulus

A pair of prime-character extensions with coprime normalized increments
turns any positive seed of residue other than zero and one into an
eventual existence theorem in its class modulo four times the modulus.
-/

namespace HadamardSeedPropagation
open HadamardModular

variable {ℓ : ℕ} [Fact ℓ.Prime]

private theorem advance {p q a seed n : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hs : (seed : ZMod ℓ) ≠ 0) (hp : p%4=3) (hq : q%4=3)
    (hpair : (p:ZMod ℓ)*q=1) (hlen : p*q=1+4*ℓ*a) (hr : (q:ZMod ℓ)=(seed:ZMod ℓ)-1)
    (hn : n ≡ seed [MOD 4*ℓ]) (h : HasMH ℓ n) : HasMH ℓ (n+4*ℓ*a) := by
  have hc := (ZMod.natCast_eq_natCast_iff n seed ℓ).mpr (hn.of_mul_left 4)
  cases n with
  | zero => exact (hs (by simpa using hc.symm)).elim
  | succ n =>
    have he : (n:ZMod ℓ)=q := by
      rw [hr,← hc,Nat.cast_succ]; ring
    have hnew := prime_character_step ℓ p q hp hq hpair h he
    convert hnew using 1; omega

/-- All sufficiently large orders in this seed's class modulo four times
the prime. The inputs give the exact factorization of the two increments. -/
theorem from_prime_pairs {p q Q a b seed : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hQ : Q.Prime)
    (hp4 : p%4=3) (hq4 : q%4=3) (hQ4 : Q%4=3)
    (hqr : (q:ZMod ℓ)=(seed:ZMod ℓ)-1) (hQr : (Q:ZMod ℓ)=(seed:ZMod ℓ)-1)
    (hpq : (p:ZMod ℓ)*q=1) (hpQ : (p:ZMod ℓ)*Q=1)
    (ha : p*q=1+4*ℓ*a) (hb : p*Q=1+4*ℓ*b) (hab : a.Coprime b)
    (hs : (seed:ZMod ℓ)≠0) (H : HasMH ℓ seed) :
    ∃ N, ∀ n, N ≤ n → n ≡ seed [MOD 4*ℓ] → HasMH ℓ n := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : Fact Q.Prime := ⟨hQ⟩
  have hℓ := (Fact.out : ℓ.Prime).pos
  exact ⟨_, HadamardSemigroup.coprime_steps (by positivity) hab (Nat.ModEq.refl seed) H
      (fun _ => advance hs hp4 hq4 hpq ha hqr)
      (fun _ => advance hs hp4 hQ4 hpQ hb hQr)⟩

/-- Any seed fills the tail of its class modulo four times an odd prime. -/
theorem eventually_seed {seed : ℕ} (hℓ : 2 < ℓ) (H : HasMH ℓ seed) :
    ∃ N, ∀ n, N ≤ n → n ≡ seed [MOD 4*ℓ] → HasMH ℓ n := by
  by_cases hz : (seed : ZMod ℓ) = 0
  · exact ⟨0, fun n _ hr => base_zero n
      (((ZMod.natCast_eq_natCast_iff _ _ _).mpr (hr.of_mul_left 4)).trans hz)⟩
  by_cases ho : (seed : ZMod ℓ) = 1
  · obtain ⟨N,hN⟩ := HadamardResidueOne.eventually_one
      ((Fact.out : ℓ.Prime).odd_of_ne_two (by omega))
    have hsr : seed ≡ 1 [MOD ℓ] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using ho)
    exact ⟨N,fun n hn hr => hN n hn ((hr.of_mul_left 4).trans hsr)⟩
  obtain ⟨p,q,Q,a,b,hp,hq,hQ,hp4,hq4,hQ4,hqr,hQr,hpq,hpQ,ha,hb,_,_,hab⟩ :=
    HadamardCoprimeSteps.coprime_prime_steps hℓ ((seed:ZMod ℓ)-1) (sub_ne_zero.mpr ho)
  exact from_prime_pairs hp hq hQ hp4 hq4 hQ4 hqr hQr hpq hpQ ha hb hab hz H

/-- One threshold works for every class in which any seed exists. -/
theorem uniform_seed_threshold (hℓ : 2 < ℓ) :
    ∃ N, ∀ n, N ≤ n → (∃ s, s ≡ n [MOD 4*ℓ] ∧ HasMH ℓ s) → HasMH ℓ n := by
  let allowed (r : Fin (4*ℓ)) := ∃ s, s ≡ r.val [MOD 4*ℓ] ∧ HasMH ℓ s
  have h := HadamardSemigroup.finite_class_threshold (by positivity : 0 < 4*ℓ) allowed
    (fun r ⟨s,hs,H⟩ => by
      obtain ⟨N,hN⟩ := eventually_seed hℓ H
      exact ⟨N,fun n hn hr => hN n hn (hr.trans hs.symm)⟩)
  obtain ⟨N,hN⟩ := h
  refine ⟨N, fun n hn ⟨s,hs,H⟩ => hN n hn ⟨s,?_,H⟩⟩
  simpa [Nat.ModEq] using hs

#print axioms from_prime_pairs
#print axioms uniform_seed_threshold

end HadamardSeedPropagation
