import Unsolved.Papers.HadamardPaleyMinorOrder
import Unsolved.Papers.HadamardOddUnitPropagation

/-!
# Signed-design expansion parameters for every order divisible by sixteen

At an arbitrary positive modulus M, prescribe the two character primes modulo
4M. At its 2-primary part the inner prime is automatically three modulo four,
because the intended quarter-order is divisible by four and the chosen Paley
minor has odd quarter-order.
-/
namespace HadamardSixteenParameters
open HadamardModular

theorem choose {M : ℕ} (hm : 0<M) (r : ℕ) :
    ∃ a p q : ℕ, 0<a ∧ HasMH 0 (4*a) ∧ p.Prime ∧ q.Prime ∧
      p%4=3 ∧ q%4=3 ∧ 1<p*q ∧ p*q≡1 [MOD 4*M] ∧ 4*r≡a*(1+q) [MOD 4*M] := by
  obtain ⟨z,m,odd,fac⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 2 (by decide)
  have oddm := Nat.not_even_iff_odd.mp (fun h => odd (even_iff_two_dvd.mp h))
  obtain ⟨a,ap,oa,H,ha,hd⟩ := HadamardPaleyMinorOrder.choose_odd oddm (4*r)
  have lift (u : ℕ) (ou : Odd u) (cp : u.Coprime m) : u.Coprime (4*M) := by
    rw [fac]
    have cu := Nat.coprime_two_right.mpr ou
    exact (cu.pow_right 2).mul_right ((cu.pow_right z).mul_right cp)
  let d := 4*(r+M*a)-a
  have le : a≤4*(r+M*a) := by have := Nat.le_mul_of_pos_left a hm; omega
  have ode : Odd d := by rw [Nat.odd_iff]; obtain ⟨s,hs⟩ := oa; dsimp [d]; omega
  have mz : (M:ZMod m)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (fac ▸ dvd_mul_left m _)
  have dc : (d:ZMod m)=((4*r:ℕ):ZMod m)-a := by
    dsimp [d]; push_cast [le]; rw [mz]; ring
  have ca := lift a oa ((ZMod.isUnit_iff_coprime a m).mp ha)
  have cd := lift d ode ((ZMod.isUnit_iff_coprime d m).mp (dc ▸ hd))
  let : NeZero (4*M) := ⟨by positivity⟩
  let AU := ZMod.unitOfCoprime a ca
  let DU := ZMod.unitOfCoprime d cd
  let V := DU/AU
  obtain ⟨q,qbig,qp,eqQ⟩ := Nat.forall_exists_prime_gt_and_eq_mod V.isUnit 2
  obtain ⟨p,pbig,pp,eqP⟩ := Nat.forall_exists_prime_gt_and_eq_mod V⁻¹.isUnit 2
  have pq : p*q≡1 [MOD 4*M] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_mul,Nat.cast_one,eqP,eqQ,V.inv_mul]
  have aq : (q:ZMod (4*M))*(a:ZMod (4*M))=d := by
    rw [eqQ]; exact congrArg Units.val (div_mul_cancel DU AU)
  have target : 4*r≡a*(1+q) [MOD 4*M] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    dsimp [d] at aq
    push_cast [le] at aq ⊢
    have zero : (4:ZMod (4*M))*M=0 := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using (ZMod.natCast_self (4*M))
    linear_combination -aq-a*zero
  have q4 : q%4=3 := by
    have t := target.of_mul_right M
    have d4 : 4∣a*(1+q) := t.dvd_iff dvd_rfl |>.mp (dvd_mul_right 4 r)
    have cp4 : a.Coprime 4 := (Nat.coprime_two_right.mpr oa).pow_right 2
    have inv := cp4.symm.dvd_of_dvd_mul_left d4
    omega
  have p4 : p%4=3 := by
    have eq : (p*q)%4=1 := pq.of_mul_right M
    rw [Nat.mul_mod,q4] at eq
    omega
  exact ⟨a,p,q,ap,H,pp,qp,p4,q4,by nlinarith,pq,target⟩

#print axioms choose
end HadamardSixteenParameters
