import Unsolved.Papers.HadamardPaleyMinorOrder
import Unsolved.Papers.HadamardOddUnitPropagation
import Unsolved.Papers.HadamardCoprimeSteps

/-!
# Marked increments avoiding prescribed odd prime factors

For every odd modulus m and every specified odd w, choose an ordinary minor and
two Paley primes to increment the order by 16 m K with K odd and coprime to mw.
A unit in the residue ring picks the sign of the starting cofactor separately
at each prime, so the prime product occupies a reduced residue class.
-/

namespace HadamardAvoidingIncrement
open HadamardModular

/-- For each prime divisor of A take b congruent to minus one when
one plus c vanishes, and to one otherwise. -/
private theorem avoid {A : ℕ} (hA : Odd A) (c : ℕ) :
    ∃ b : ℕ, 0<b ∧ Odd b ∧ b.Coprime A ∧ (1+c*b).Coprime A := by
  have pos : 0<A := by obtain ⟨j,hj⟩ := hA; omega
  let t := (1+c)^A.factorial
  let b := 2*t-1
  have tp : 0<t := pow_pos (by omega) _
  have bp : 0<b := by dsimp [b]; omega
  have ob : Odd b := by rw [Nat.odd_iff]; dsimp [b]; omega
  have localTest (p : ℕ) (hp : p.Prime) (hd : p∣A) :
      (b:ZMod p)≠0 ∧ (1+(c:ZMod p)*b)≠0 := by
    let : Fact p.Prime := ⟨hp⟩
    have oddp : (2:ZMod p)≠0 := by
      intro h
      have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h)
      exact hA.not_two_dvd_nat (e ▸ hd)
    have castb : (b:ZMod p)=2*(1+(c:ZMod p))^A.factorial-1 := by
      dsimp [b,t]; push_cast [show 1≤2*(1+c)^A.factorial by dsimp [t] at tp; omega]; ring
    by_cases z : 1+(c:ZMod p)=0
    · rw [z,zero_pow (Nat.factorial_pos _).ne',mul_zero,zero_sub] at castb
      rw [castb]
      exact ⟨neg_ne_zero.mpr one_ne_zero,fun h => oddp (by linear_combination h+z)⟩
    · obtain ⟨v,hv⟩ := Nat.dvd_factorial (show 0<p-1 by have := hp.two_le; omega)
        (show p-1≤A by have := Nat.le_of_dvd pos hd; omega)
      rw [hv,pow_mul,ZMod.pow_card_sub_one_eq_one z,one_pow] at castb
      have eq : (b:ZMod p)=1 := by linear_combination castb
      rw [eq,mul_one]; exact ⟨one_ne_zero,z⟩
  refine ⟨b,bp,ob,Nat.coprime_of_dvd (fun p hp hb h => (localTest p hp h).1
    ((ZMod.natCast_eq_zero_iff ..).mpr hb)),Nat.coprime_of_dvd (fun p hp hb h => (localTest p hp h).2 ?_)⟩
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] using (ZMod.natCast_eq_zero_iff (1+c*b) p).mpr hb

theorem choose {m w : ℕ} (hm : Odd m) (hw : Odd w) (r : ℕ) :
    ∃ s p q K : ℕ, HasMH 0 s ∧ p.Prime ∧ q.Prime ∧ p%4=3 ∧ q%4=3 ∧
      p*q≡1 [MOD m] ∧ r≡s*(1+q) [MOD m] ∧ 0<K ∧ Odd K ∧
      (m*w).Coprime K ∧ s*(p*q-1)=m*(16*K) := by
  let A := m*w
  let c := 4*m
  let d := 4*A
  have oA : Odd A := hm.mul hw
  have mp : 0<m := by obtain ⟨j,hj⟩ := hm; omega
  have Ap : 0<A := by obtain ⟨j,hj⟩ := oA; omega
  have cp : 0<c := by dsimp [c]; omega
  have dp : 0<d := by dsimp [d]; omega
  let : NeZero A := ⟨Ap.ne'⟩
  have mA : m∣A := dvd_mul_right m w
  have four : (4:ℕ).Coprime A := (Nat.coprime_two_left.mpr oA).pow_left 2
  let fourUnit := ((ZMod.isUnit_iff_coprime 4 A).mpr four).unit
  let j := ((↑fourUnit⁻¹ : ZMod A)*r).val
  have jr : 4*j≡r [MOD A] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [j,Nat.cast_mul,ZMod.natCast_zmod_val]
    change (fourUnit:ZMod A)*(↑fourUnit⁻¹*r)=(r:ZMod A)
    rw [← mul_assoc,fourUnit.mul_inv,one_mul]
  obtain ⟨a,ap,oa,H,au,du⟩ := HadamardPaleyMinorOrder.choose_odd oA j
  let V := du.unit/au.unit
  obtain ⟨q,qbig,qp,q4,qr⟩ := HadamardOddUnitPropagation.prime_three oA V 2
  have qcA : q.Coprime A := (ZMod.isUnit_iff_coprime q A).mp (qr ▸ V.isUnit)
  have qc4 : q.Coprime 4 := (Nat.coprime_two_right.mpr (qp.odd_of_ne_two (by omega))).pow_right 2
  have eq := congrArg Units.val (div_mul_cancel du.unit au.unit)
  change (V:ZMod A)*(au.unit:ZMod A)=du.unit at eq
  rw [au.unit_spec,du.unit_spec] at eq
  have jmod : j ≡ a*(1+q) [MOD A] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    rw [qr]
    linear_combination -eq
  obtain ⟨b,bp,ob,bA,ab⟩ := avoid oA c
  have oc : Odd (1+c*b) := by dsimp [c]; exact ⟨2*(m*b),by ring⟩
  have odd4 : (1+c*b).Coprime 4 := (Nat.coprime_two_right.mpr oc).pow_right 2
  have unitc : (1+c*b).Coprime c := by simp
  have qper : q.Coprime (c*d) :=
    (qc4.mul_right (qcA.of_dvd_right mA)).mul_right (qc4.mul_right qcA)
  obtain ⟨p,plarge,pp,hr⟩ := HadamardCoprimeSteps.prime_product_residue (c*d) q (1+c*b) (1+c*b)
    (Nat.mul_pos cp dp).ne' qper (unitc.mul_right (odd4.mul_right ab))
  have large : 1+c*b≤q*p := plarge.le.trans (Nat.le_mul_of_pos_left _ qp.pos)
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' large).mp hr.symm
  let h := b+d*z
  have prod : p*q=1+c*h := by
    calc
      p*q=(1+c*b)+(q*p-(1+c*b)) := by rw [mul_comm p q]; omega
      _=_ := by rw [hz]; dsimp [h]; ring
  have hmod : p*q≡1 [MOD c] := by rw [prod]; simp [Nat.ModEq]
  have p4 : p%4=3 := by
    have h : (p*q)%4=1 := hmod.of_dvd (dvd_mul_right 4 m)
    rw [Nat.mul_mod,q4] at h
    omega
  have hodd : Odd h := by
    obtain ⟨i,hi⟩ := ob
    exact ⟨i+2*(A*z),by dsimp [h,d]; rw [hi]; ring⟩
  have hcop : h.Coprime A := by
    have z0 := ((dvd_mul_left A 4).trans (dvd_mul_right d z)).modEq_zero_nat
    have congr : h≡b [MOD A] := by simpa only [h,Nat.add_zero] using (Nat.ModEq.refl b).add z0
    exact congr.gcd_eq.trans bA
  refine ⟨4*a,p,q,a*h,H,pp,qp,p4,q4,hmod.of_dvd (dvd_mul_left m 4),?_,
    Nat.mul_pos ap (by dsimp [h]; omega),oa.mul hodd,((ZMod.isUnit_iff_coprime a A).mp au).symm.mul_right hcop.symm,?_⟩
  · simpa only [Nat.mul_assoc] using (jr.symm.trans (jmod.mul_left 4)).of_dvd mA
  · rw [prod,Nat.add_sub_cancel_left]; dsimp [c]; ring

#print axioms choose
end HadamardAvoidingIncrement
