import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

/-!
# Coprime increments from two pairs of primes

Take `C = 4 * ℓ`. Both pairs can use the same outer prime `p`. Dirichlet's
theorem first supplies a prime `q` with `p*q ≡ 1+2*C (mod C*(C+1))`, then
one with `p*Q ≡ 1+C (mod p*q−1)`. The first increment divided by `C` is
two modulo `C+1`. The second is one modulo the first.
-/

namespace HadamardCoprimeSteps

/-- Prescribe the product of a fixed unit and a prime beyond any bound. -/
theorem prime_product_residue (m p t bound : ℕ) (hm : m ≠ 0)
    (hp : p.Coprime m) (ht : t.Coprime m) :
    ∃ q > bound, q.Prime ∧ p*q ≡ t [MOD m] := by
  have : NeZero m := ⟨hm⟩
  have hpu := (ZMod.isUnit_iff_coprime p m).mpr hp
  have htu := (ZMod.isUnit_iff_coprime t m).mpr ht
  let s : (ZMod m)ˣ := hpu.unit⁻¹ * htu.unit
  obtain ⟨q, hbound, hq, hres⟩ := Nat.forall_exists_prime_gt_and_eq_mod s.isUnit bound
  refine ⟨q,hbound,hq,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_mul, hres, ← hpu.unit_spec, ← htu.unit_spec]
  change (hpu.unit : ZMod m) * ↑(hpu.unit⁻¹ * htu.unit) = ↑htu.unit
  rw [← Units.val_mul, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Extend a prescribed unit modulo an odd prime to a prime three modulo four. -/
theorem prime_three_mod_four {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 2 < ℓ)
    (x : ZMod ℓ) (hx : x ≠ 0) (bound : ℕ) :
    ∃ p > bound, p.Prime ∧ p % 4 = 3 ∧ (p : ZMod ℓ) = x := by
  have hpℓ := Fact.out (p := ℓ.Prime)
  have h₂ : (2 : ℕ).Coprime ℓ := (Nat.coprime_primes Nat.prime_two hpℓ).mpr (by omega)
  have h₄ : (4 : ℕ).Coprime ℓ := Nat.coprime_mul_iff_left.mpr ⟨h₂,h₂⟩
  let z := Nat.chineseRemainder h₄ 3 x.val
  have hz4 : (z : ℕ).Coprime 4 := z.property.1.gcd_eq.trans (by decide)
  have hzx : (z : ℕ).Coprime ℓ := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr z.property.2, ZMod.natCast_zmod_val]
    exact isUnit_iff_ne_zero.mpr hx
  obtain ⟨p, hbound, hp, hres⟩ := Nat.forall_exists_prime_gt_and_modEq bound
    (by positivity : 4*ℓ ≠ 0) (hz4.mul_right hzx)
  refine ⟨p,hbound,hp,((hres.of_mul_right ℓ).trans z.property.1 : p ≡ 3 [MOD 4]), ?_⟩
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((hres.of_mul_left 4).trans z.property.2)

/-- For any even `C` and any sufficiently large prime `p`, two products
`p*q` and `p*Q` are one modulo `C`, with coprime positive quotients
after subtracting one. -/
theorem coprime_increments {C p : ℕ} (hC : 0 < C) (hEven : Even C)
    (hp : p.Prime) (hlarge : C*(C+1) < p) :
    ∃ q Q a b : ℕ, q.Prime ∧ Q.Prime ∧ p*q = 1+C*a ∧ p*Q = 1+C*b ∧
      0 < a ∧ 0 < b ∧ a.Coprime b := by
  have hfirst : (1+2*C).Coprime (C*(C+1)) := by
    apply Nat.coprime_mul_iff_right.mpr
    constructor
    · simp
    · rw [show 1+2*C = C+(C+1) by omega, Nat.coprime_add_self_left]
      simp
  have hpc : p.Coprime (C*(C+1)) := hp.coprime_iff_not_dvd.mpr
    (fun hd => (Nat.le_of_dvd (by positivity) hd).not_gt hlarge)
  obtain ⟨q,hql,hq,hpq⟩ := prime_product_residue (C*(C+1)) p (1+2*C) (1+2*C)
    (by positivity) hpc hfirst
  have hle : 1+2*C ≤ p*q := hql.le.trans (Nat.le_mul_of_pos_left q hp.pos)
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hle).mp hpq.symm
  let a := 2+(C+1)*k
  have hprod : p*q = 1+C*a := by
    calc
      p*q = (1+2*C)+(p*q-(1+2*C)) := by omega
      _ = 1+C*a := by rw [hk]; dsimp [a]; ring
  have ha : 0 < a := by dsimp [a]; omega
  have ha₁ : (1+C).Coprime a := by
    have hcodd : Odd (1+C) := by obtain ⟨w,hw⟩ := hEven; exact ⟨w, by omega⟩
    simpa [a, add_comm 1 C] using (Nat.coprime_two_right.mpr hcodd)
  have hpc' : p.Coprime (C*a) := Nat.coprime_of_mul_modEq_one q (by
    rw [hprod]
    simp [Nat.ModEq])
  have hsecond : (1+C).Coprime (C*a) := (by simp : (1+C).Coprime C).mul_right ha₁
  obtain ⟨Q,hQl,hQ,hpQ⟩ := prime_product_residue (C*a) p (1+C) (1+C)
    (by positivity) hpc' hsecond
  have hle' : 1+C ≤ p*Q := hQl.le.trans (Nat.le_mul_of_pos_left Q hp.pos)
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hle').mp hpQ.symm
  refine ⟨q,Q,a,1+a*j,hq,hQ,hprod,?_,ha,by omega,by simp⟩
  calc
    p*Q = (1+C)+(p*Q-(1+C)) := by omega
    _ = 1+C*(1+a*j) := by rw [hj]; ring

/-- Both character-block increments divided by `4ℓ` are positive and
coprime. The two inner primes have the prescribed residue `u`, and the
common outer prime has its inverse residue. -/
theorem coprime_prime_steps {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 2 < ℓ) (u : ZMod ℓ) (hu : u ≠ 0) :
    ∃ p q Q a b : ℕ, p.Prime ∧ q.Prime ∧ Q.Prime ∧ p%4=3 ∧ q%4=3 ∧ Q%4=3 ∧
      (q : ZMod ℓ)=u ∧ (Q : ZMod ℓ)=u ∧ (p : ZMod ℓ)*(q : ZMod ℓ)=1 ∧
      (p : ZMod ℓ)*(Q : ZMod ℓ)=1 ∧ p*q=1+(4*ℓ)*a ∧ p*Q=1+(4*ℓ)*b ∧
      0<a ∧ 0<b ∧ a.Coprime b := by
  obtain ⟨p,hlp,hp,hp4,hpu⟩ := prime_three_mod_four hℓ u⁻¹ (inv_ne_zero hu) ((4*ℓ)*(4*ℓ+1))
  obtain ⟨q,Q,a,b,hq,hQ,hqa,hQb,ha,hb,hab⟩ := coprime_increments
    (by positivity) (show Even (4*ℓ) from ⟨2*ℓ,by omega⟩) hp hlp
  have convert_residue (z k : ℕ) (he : p*z=1+(4*ℓ)*k) :
      z%4=3 ∧ (z : ZMod ℓ)=u ∧ (p : ZMod ℓ)*(z : ZMod ℓ)=1 := by
    have h4 : p*z ≡ 1 [MOD 4] := by
      rw [he, show 4*ℓ*k = 4*(ℓ*k) by ring]
      simp [Nat.ModEq]
    have hfour : z%4=3 := by
      have hh : (p%4*(z%4))%4 = 1 := by simpa [Nat.mul_mod] using (show p*z % 4 = 1 from h4)
      rw [hp4] at hh
      omega
    have hz : (p : ZMod ℓ)*(z : ZMod ℓ)=1 := by
      rw [← Nat.cast_mul, he]
      simp
    refine ⟨hfour, ?_, hz⟩
    rw [hpu] at hz
    simpa [← mul_assoc, hu] using congrArg (u * ·) hz
  obtain ⟨hq4,hqu,hpq⟩ := convert_residue q a hqa
  obtain ⟨hQ4,hQu,hpQ⟩ := convert_residue Q b hQb
  exact ⟨p,q,Q,a,b,hp,hq,hQ,hp4,hq4,hQ4,hqu,hQu,hpq,hpQ,hqa,hQb,ha,hb,hab⟩

#print axioms prime_product_residue
#print axioms coprime_prime_steps

end HadamardCoprimeSteps
