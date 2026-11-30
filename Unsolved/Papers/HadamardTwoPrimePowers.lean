import Unsolved.Papers.HadamardWilsonBrouwer
import Unsolved.Papers.HadamardProgressionSeeds
import Unsolved.Papers.HadamardCoprimeQuarter
import Unsolved.Papers.HadamardUnitClasses
import Unsolved.Papers.HadamardMod128

/-!
STATUS: PARTIAL

# The eventual spectrum modulo four times two odd prime powers

The three integers k, 2k−1 and 4k−1 have disjoint prime supports. If a
modulus has only two odd prime divisors, at least one of these integers
is a unit. The Wilson–Brouwer block supplies the half-order case.
See the dated literature check in TARGETS.md and the proof in
search/Wiki2/hadamard_wilson_brouwer.md.
-/

namespace HadamardTwoPrimePowers
open HadamardModular HadamardWilsonBrouwer

/-- A common threshold for the half-order predecessor classes at any odd modulus. -/
theorem eventually_half_unit
    {m : ℕ} (hm : Odd m) : ∃ B : ℕ, ∀ k : ℕ, B≤k → (2*k-1).Coprime m → HasMH (4*m) (4*k) := by
  have mpos : 0<m := by obtain ⟨x,hx⟩ := hm; omega
  let good (r : Fin m) := IsUnit (2*(r.val:ZMod m)-1)
  obtain ⟨B,hB⟩ := HadamardSemigroup.finite_class_threshold (P:=fun k => HasMH (4*m) (4*k)) mpos good (by
    intro r hr
    let k := m+r.val
    have kpos : 0<k := by dsimp [k]; omega
    have hkr : k≡r.val [MOD m] := by simp [k,Nat.ModEq]
    have hc : (2*k-1).Coprime m := by
      apply (ZMod.isUnit_iff_coprime _ _).mp
      simpa only [Nat.cast_sub (by omega : 1≤2*k),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
        (ZMod.natCast_eq_natCast_iff ..).mpr hkr] using (show IsUnit (2*(r.val:ZMod m)-1) from hr)
    obtain ⟨t,tp,tm,step⟩ := HadamardWilsonBrouwer.step hm kpos hc
    apply HadamardProgressionSeeds.tail_of_step hm tp tm
    intro n hn H
    simpa only [Nat.mul_add] using step (4*n) ((hn.trans hkr.symm).mul_left' 4) H)
  refine ⟨B+1,fun k hk hc => hB k (by omega) ?_⟩
  have h := (ZMod.isUnit_iff_coprime _ _).mpr hc
  simpa [good,Nat.cast_sub (by omega : 1≤2*k)] using h

private theorem one_prime {p q a b n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : ¬ n.Coprime (p^a*q^b)) : p∣n ∨ q∣n := by
  by_contra! hn
  exact h (((hp.coprime_iff_not_dvd.mpr hn.1).symm.pow_right a).mul_right
    ((hq.coprime_iff_not_dvd.mpr hn.2).symm.pow_right b))

/-- The three local conditions exhaust every quarter-order at a product
of two prime powers. Neither the primes nor the exponents must be distinct. -/
theorem three_units {p q a b k : ℕ} (hp : p.Prime) (hq : q.Prime) (hk : 0<k) :
    k.Coprime (p^a*q^b) ∨ (2*k-1).Coprime (p^a*q^b) ∨ (4*k-1).Coprime (p^a*q^b) := by
  by_contra! h
  have exc (l : ℕ) (hl : l.Prime) :
      (l∣k → ¬l∣2*k-1) ∧ (l∣k → ¬l∣4*k-1) ∧ (l∣2*k-1 → ¬l∣4*k-1) := by
    refine ⟨fun u v => hl.not_dvd_one ?_,fun u v => hl.not_dvd_one ?_,fun u v => hl.not_dvd_one ?_⟩
    · have e := Nat.dvd_sub (u.trans (dvd_mul_left k 2)) v
      rwa [show 2*k-(2*k-1)=1 by omega] at e
    · have e := Nat.dvd_sub (u.trans (dvd_mul_left k 4)) v
      rwa [show 4*k-(4*k-1)=1 by omega] at e
    · have e := Nat.dvd_sub v (u.trans (dvd_mul_left (2*k-1) 2))
      rwa [show (4*k-1)-2*(2*k-1)=1 by omega] at e
  have hp' := exc p hp
  have hq' := exc q hq
  have h1 := one_prime hp hq h.1
  have h2 := one_prime hp hq h.2.1
  have h3 := one_prime hp hq h.2.2
  tauto

/-- The complete eventual spectrum at a modulus four times two odd prime powers. -/
theorem eventually_iff_four_dvd
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (a b : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH (4*(p^a*q^b)) n ↔ 4∣n) := by
  let m := p^a*q^b
  have hm : Odd m := (hop.pow (n:=a)).mul (hoq.pow (n:=b))
  have hmpos : 0<m := by obtain ⟨z,hz⟩ := hm; omega
  obtain ⟨C,hC⟩ := HadamardCoprimeQuarter.eventually_coprime_quarter hm
  obtain ⟨T,hT⟩ := eventually_half_unit hm
  obtain ⟨U,hU⟩ := HadamardUnitClasses.eventually_unit (m:=4*m) (by positivity) (dvd_mul_right _ _)
  refine ⟨4*(max C (max T U)+1),fun n hn => ⟨HadamardMod128.four_dvd_of_three_rows
    (dvd_mul_right _ _) (by omega),?_⟩⟩
  rintro ⟨k,rfl⟩
  have hk : 0<k := by omega
  rcases three_units (a:=a) (b:=b) hp hq hk with u|v|w
  · exact hC k (by omega) u
  · exact hT k (by omega) v
  · have h4 : (4*k-1).Coprime 4 := (Nat.coprime_two_right.mpr (show Odd (4*k-1) from ⟨2*k-1,by omega⟩)).pow_right 2
    have hunit := (ZMod.isUnit_iff_coprime (4*k-1) (4*m)).mpr (h4.mul_right w)
    apply hU _ (by omega) (dvd_mul_right _ _)
    simpa only [Nat.cast_sub (by omega : 1≤4*k),Nat.cast_one] using hunit

#print axioms three_units
#print axioms eventually_half_unit
#print axioms eventually_iff_four_dvd
end HadamardTwoPrimePowers
