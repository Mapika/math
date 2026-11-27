import Unsolved.Papers.HadamardPaleyMinorOrder
import Unsolved.Papers.HadamardOddUnitPropagation

/-!
# Parameters for an ordinary-minor extension in every odd-modulus class

A prime pair both congruent to three modulo four gives a character block
of size one modulo 4m, with prescribed row product. Only the order of the
chosen minor is used to prescribe the two primes.
-/

namespace HadamardOddPartParameters
open HadamardModular

theorem choose_with_unit {m : ℕ} (hm : Odd m) (r : ℕ) :
    ∃ a p q : ℕ, 0<a ∧ IsUnit (a : ZMod m) ∧ HasMH 0 (4*a) ∧ p.Prime ∧ q.Prime ∧
      p%4=3 ∧ q%4=3 ∧ 1<p*q ∧ p*q≡1 [MOD 4*m] ∧ r≡a*(1+q) [MOD m] := by
  obtain ⟨a,ha,H,au,du⟩ := HadamardPaleyMinorOrder.choose hm r
  let v := du.unit / au.unit
  obtain ⟨q,hq,hqP,hq4,hqv⟩ := HadamardOddUnitPropagation.prime_three hm v 2
  obtain ⟨p,hp,hpP,hp4,hpv⟩ := HadamardOddUnitPropagation.prime_three hm v⁻¹ 2
  have prod : p*q≡1 [MOD m] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_mul,Nat.cast_one,hpv,hqv,v.inv_mul]
  have four : p*q≡1 [MOD 4] := by
    change (p*q)%4=1
    rw [Nat.mul_mod,hp4,hq4]
  refine ⟨a,p,q,ha,au,H,hpP,hqP,hp4,hq4,by nlinarith,
    (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_two_left.mpr hm).pow_left 2)).mp ⟨four,prod⟩,?_⟩
  have eq := congrArg Units.val (div_mul_cancel du.unit au.unit)
  change (v : ZMod m)*(au.unit : ZMod m)=du.unit at eq
  rw [au.unit_spec,du.unit_spec] at eq
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  rw [hqv]
  linear_combination -eq

theorem choose {m : ℕ} (hm : Odd m) (r : ℕ) :
    ∃ a p q : ℕ, 0<a ∧ HasMH 0 (4*a) ∧ p.Prime ∧ q.Prime ∧
      p%4=3 ∧ q%4=3 ∧ 1<p*q ∧ p*q≡1 [MOD 4*m] ∧ r≡a*(1+q) [MOD m] := by
  obtain ⟨a,p,q,ha,_,H,hp,hq,p4,q4,lt,prod,res⟩ := choose_with_unit hm r
  exact ⟨a,p,q,ha,H,hp,hq,p4,q4,lt,prod,res⟩

#print axioms choose
end HadamardOddPartParameters
