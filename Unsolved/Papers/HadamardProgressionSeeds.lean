import Unsolved.Papers.HadamardPaleyUnitSeed
import Unsolved.Papers.HadamardSquareSeed
import Unsolved.Papers.HadamardTensorScale

/-!
# Arbitrarily large modular Hadamard seeds in every progression of quarter-orders

Extract the gcd with the period. An ordinary Paley order absorbs the gcd,
and an odd affine-square seed removes the freely chosen unit-square twist.
Consequently a single positive class-preserving increment suffices for
eventual existence in that class.
-/

namespace HadamardProgressionSeeds
open HadamardModular

/-- The modulus and the congruence progression are independent. -/
theorem arbitrarily_large {m D : ℕ} (hm : Odd m) (hD : 0<D) (r bound : ℕ) :
    ∃ seed : ℕ, bound<seed ∧ seed ≡ r [MOD D] ∧ HasMH (4*m) (4*seed) := by
  let g := r.gcd D
  let d := D/g
  have hg : 0<g := Nat.gcd_pos_of_pos_right r hD
  have hgd : g*d=D := Nat.mul_div_cancel' (Nat.gcd_dvd_right r D)
  have hd : 0<d := Nat.pos_of_mul_pos_left (hgd ▸ hD)
  have hgr : g*(r/g)=r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r D)
  let : NeZero d := ⟨hd.ne'⟩
  have ha : (r/g).Coprime d := Nat.coprime_div_gcd_div_gcd hg
  let a := ZMod.unitOfCoprime (r/g) ha
  obtain ⟨c,x,hc,hx,he,Hc⟩ := HadamardPaleyUnitSeed.multiple_for_class hg hd a
  let xu := ZMod.unitOfCoprime x hx
  obtain ⟨t,ht,hp,htx⟩ := Nat.forall_exists_prime_gt_and_eq_mod xu⁻¹.isUnit (bound+m+2)
  let : Fact t.Prime := ⟨hp⟩
  have Ht := HadamardSquareSeed.of_odd_prime hm (show m<t by omega) (hp.odd_of_ne_two (by omega))
  have eq : (c*(t*t) : ℕ) ≡ r/g [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    rw [he,htx]
    change (a:ZMod d)*(xu:ZMod d)^2*(↑xu⁻¹*↑xu⁻¹) = a
    calc
      _ = (a:ZMod d)*((↑xu:ZMod d)*↑xu⁻¹)^2 := by ring
      _ = a := by rw [xu.mul_inv]; ring
  let seed := g*(c*(t*t))
  have hbound : bound<seed := by
    have htpos : 0<t := by omega
    exact lt_of_lt_of_le (by omega : bound<t)
      ((Nat.le_mul_of_pos_left t htpos).trans ((Nat.le_mul_of_pos_left _ hc).trans
        (Nat.le_mul_of_pos_left _ hg)))
  refine ⟨seed,hbound,by simpa only [seed,hgr,hgd] using eq.mul_left' g,?_⟩
  obtain ⟨M,hs,hM⟩ := (hasMH_iff_integer _ _).mp (tensor_scale Hc Ht)
  have hdiv : 4*m ∣ 4*(g*c)*m := ⟨g*c,by ring⟩
  have H : HasMH (4*m) (4*(g*c)*(t*t)) := (hasMH_iff_integer _ _).mpr
    ⟨M,hs,fun i j => (hM i j).of_dvd (by exact_mod_cast hdiv)⟩
  simpa only [seed,Nat.mul_assoc] using H

/-- Once a single fixed increment is available at every order in a
class, take one seed in each finer class modulo that increment. -/
theorem tail_of_step {m t r : ℕ} (hm : Odd m) (ht : 0<t) (hmt : m∣t)
    (step : ∀ k : ℕ, k ≡ r [MOD m] → HasMH (4*m) (4*k) → HasMH (4*m) (4*(k+t))) :
    ∃ B : ℕ, ∀ k : ℕ, B≤k → k ≡ r [MOD m] → HasMH (4*m) (4*k) := by
  obtain ⟨B,hB⟩ := HadamardSemigroup.finite_class_threshold
    (P:=fun k => HasMH (4*m) (4*k)) ht (fun z => z.val ≡ r [MOD m]) (by
      intro z hz
      obtain ⟨s,_,hs,H⟩ := arbitrarily_large hm ht z.val 0
      have grow (j : ℕ) : HasMH (4*m) (4*(s+t*j)) := by
        induction j with
        | zero => simpa using H
        | succ j ih =>
          have h0 := (hmt.trans (dvd_mul_right t j)).modEq_zero_nat
          have hr : s+t*j ≡ r [MOD m] := by simpa using ((hs.of_dvd hmt).trans hz).add h0
          simpa only [Nat.mul_succ,Nat.add_assoc] using step _ hr ih
      refine ⟨s,fun k hk hkr => ?_⟩
      obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add hk).mp (hs.trans hkr.symm)
      simpa only [hj,Nat.mul_comm t j] using grow j)
  refine ⟨B,fun k hk hkr => hB k hk ?_⟩
  change k%t ≡ r [MOD m]
  exact (Nat.mod_modEq k t).of_dvd hmt |>.trans hkr

#print axioms arbitrarily_large
#print axioms tail_of_step
end HadamardProgressionSeeds
