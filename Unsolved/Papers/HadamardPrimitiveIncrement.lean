import Unsolved.Papers.HadamardAvoidingIncrement

/-!
# An increment with the exact required prime factors at the modulus

At any fixed odd modulus and residue, choose the minor size and the
two Paley primes so the increase in order is mL with L coprime to m.
Prescribing the prime product modulo (4m)² controls this extra factor.
-/
namespace HadamardPrimitiveIncrement
open HadamardModular

theorem choose {m : ℕ} (hm : Odd m) (r : ℕ) :
    ∃ s p q L : ℕ, HasMH 0 s ∧ p.Prime ∧ q.Prime ∧ p%4=3 ∧ q%4=3 ∧
      p*q≡1 [MOD m] ∧ r≡s*(1+q) [MOD m] ∧
      0<L ∧ m.Coprime L ∧ s*(p*q-1)=m*L := by
  obtain ⟨s,p,q,K,H,hp,hq,p4,q4,prod,res,kpos,_,cop,eq⟩ :=
    HadamardAvoidingIncrement.choose hm (by decide : Odd 1) r
  have four : (4:ℕ).Coprime m := (Nat.coprime_two_left.mpr hm).pow_left 2
  have sixteen : m.Coprime 16 := (four.pow_left 2).symm
  refine ⟨s,p,q,16*K,H,hp,hq,p4,q4,prod,res,by positivity,?_,eq⟩
  exact sixteen.mul_right (by simpa only [mul_one] using cop)

#print axioms choose
end HadamardPrimitiveIncrement
