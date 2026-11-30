import Unsolved.Papers.HadamardTwoPrimePowers
import Unsolved.Papers.HadamardSingularSquareSeed

/-!
STATUS: PARTIAL

# Eventual modular Hadamard existence at three split primes

For three distinct odd primes at which two is a square, all sufficiently large
multiples of four occur modulo four times their product. Independent of the
order, each missing unit test assigns one of the three primes to a different
linear form. Chinese remaindering the residues zero, one half, and one fourth
gives a square with unit predecessor at the native modulus. Compare Kuperberg
(arXiv:1409.0148), whose design theorems treat prime moduli, and the dated
comparison in TARGETS.md.
-/

namespace HadamardThreeSplitPrimes
open HadamardModular

private theorem joinsquare {a b k : ℕ} (h : a.Coprime b)
    (ha : IsSquare (k:ZMod a)) (hb : IsSquare (k:ZMod b)) : IsSquare (k:ZMod (a*b)) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  let e := ZMod.chineseRemainder h
  refine ⟨e.symm (u,v),e.injective ?_⟩
  rw [map_natCast,map_mul,e.apply_symm_apply]
  exact Prod.ext hu hv

private theorem role_disjoint {p k : ℕ} (hp : p.Prime) (hk : 0<k) :
    (p∣k → ¬p∣2*k-1) ∧ (p∣k → ¬p∣4*k-1) ∧ (p∣2*k-1 → ¬p∣4*k-1) := by
  refine ⟨fun a b => hp.not_dvd_one ?_, fun a b => hp.not_dvd_one ?_, fun a b => hp.not_dvd_one ?_⟩
  · simpa only [show 2*k-(2*k-1)=1 by omega] using Nat.dvd_sub (a.trans (dvd_mul_left k 2)) b
  · simpa only [show 4*k-(4*k-1)=1 by omega] using Nat.dvd_sub (a.trans (dvd_mul_left k 4)) b
  · simpa only [show (4*k-1)-2*(2*k-1)=1 by omega] using Nat.dvd_sub b (a.trans (dvd_mul_left (2*k-1) 2))

private theorem roles {p q r k : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hk : 0<k)
    (u : ¬k.Coprime (p*q*r)) (v : ¬(2*k-1).Coprime (p*q*r)) (w : ¬(4*k-1).Coprime (p*q*r)) :
    (p∣k ∨ p∣2*k-1 ∨ p∣4*k-1) ∧
    (q∣k ∨ q∣2*k-1 ∨ q∣4*k-1) ∧ (r∣k ∨ r∣2*k-1 ∨ r∣4*k-1) := by
  have somePrime (j : ℕ) (h : ¬j.Coprime (p*q*r)) : p∣j ∨ q∣j ∨ r∣j := by
    by_contra! d
    exact h (((hp.coprime_iff_not_dvd.mpr d.1).symm.mul_right
      (hq.coprime_iff_not_dvd.mpr d.2.1).symm).mul_right (hr.coprime_iff_not_dvd.mpr d.2.2).symm)
  have A := somePrime _ u
  have B := somePrime _ v
  have C := somePrime _ w
  have P := role_disjoint hp hk
  have Q := role_disjoint hq hk
  have R := role_disjoint hr hk
  rcases P with ⟨p1,p2,p3⟩
  rcases Q with ⟨q1,q2,q3⟩
  rcases R with ⟨r1,r2,r3⟩
  rcases A with a|a|a <;> rcases B with b|b|b <;> rcases C with c|c|c <;>
    first | exact False.elim (p1 a b) | exact False.elim (p2 a c) | exact False.elim (p3 b c)
          | exact False.elim (q1 a b) | exact False.elim (q2 a c) | exact False.elim (q3 b c)
          | exact False.elim (r1 a b) | exact False.elim (r2 a c) | exact False.elim (r3 b c)
          | solve_by_elim (maxDepth := 12) [And.intro, Or.inl, Or.inr]

private theorem square_predecessor {p k : ℕ} (hp : p.Prime) (hk : 0<k) (odd : Odd p)
    (sq : IsSquare (2:ZMod p)) (cases : p∣k ∨ p∣2*k-1 ∨ p∣4*k-1) :
    IsSquare (k:ZMod p) ∧ (k-1).Coprime p := by
  let : Fact p.Prime := ⟨hp⟩
  have p3 : p≠3 := by
    rintro rfl
    obtain ⟨v,hv⟩ := sq
    fin_cases v <;> contradiction
  have unit (c : (k:ZMod p)≠1) : (k-1).Coprime p := by
    apply (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have z := (ZMod.natCast_eq_zero_iff _ p).mpr h
    rw [Nat.cast_sub (by omega : 1≤k),Nat.cast_one] at z
    exact c (sub_eq_zero.mp z)
  rcases cases with h|h|h
  · have e := (ZMod.natCast_eq_zero_iff ..).mpr h
    exact ⟨e ▸ IsSquare.zero, unit (e ▸ zero_ne_one)⟩
  · have e := (ZMod.natCast_eq_zero_iff ..).mpr h
    rw [Nat.cast_sub (by omega : 1≤2*k),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at e
    obtain ⟨v,hv⟩ := sq
    refine ⟨⟨v*k,?_⟩,unit (fun h => one_ne_zero (by rw [h] at e; linear_combination e))⟩
    linear_combination - ↑k * e + (k:ZMod p)^2 * hv
  · have e := (ZMod.natCast_eq_zero_iff ..).mpr h
    rw [Nat.cast_sub (by omega : 1≤4*k),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at e
    have z : (3:ZMod p)≠0 := by
      change ((3:ℕ):ZMod p)≠0
      exact fun a => p3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff ..).mp a))
    refine ⟨⟨2*k,?_⟩,unit (fun h => z (by rw [h] at e; linear_combination e))⟩
    linear_combination -(k:ZMod p) * e

/-- Squarefree modulus with three distinct odd prime factors at each of which
two is a square (equivalently, each prime is one or seven modulo eight). -/
theorem spectrum {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (op : Odd p) (oq : Odd q) (orr : Odd r) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (sp : IsSquare (2:ZMod p)) (sq : IsSquare (2:ZMod q)) (sr : IsSquare (2:ZMod r)) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → (HasMH (4*(p*q*r)) n ↔ 4∣n) := by
  let m := p*q*r
  have hm : Odd m := (op.mul oq).mul orr
  have pos : 0<m := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  obtain ⟨C,hC⟩ := HadamardCoprimeQuarter.eventually_coprime_quarter hm
  obtain ⟨T,hT⟩ := HadamardTwoPrimePowers.eventually_half_unit hm
  obtain ⟨U,hU⟩ := HadamardUnitClasses.eventually_unit (m:=4*m) (by positivity) (dvd_mul_right _ _)
  obtain ⟨S,hS⟩ := HadamardSingularSquareSeed.eventually_square_predecessor hm
  refine ⟨4*(max (max C T) (max U S)+1),fun n hn => ⟨HadamardMod128.four_dvd_of_three_rows
    (dvd_mul_right _ _) (by omega),?_⟩⟩
  rintro ⟨k,rfl⟩
  have hk : 0<k := by omega
  by_cases a : k.Coprime m
  · exact hC k (by omega) a
  by_cases b : (2*k-1).Coprime m
  · exact hT k (by omega) b
  by_cases c : (4*k-1).Coprime m
  · have h4 : (4*k-1).Coprime 4 := (Nat.coprime_two_right.mpr (show Odd (4*k-1) from ⟨2*k-1,by omega⟩)).pow_right 2
    have hu := (ZMod.isUnit_iff_coprime (4*k-1) (4*m)).mpr (h4.mul_right c)
    apply hU _ (by omega) (dvd_mul_right _ _)
    simpa only [Nat.cast_sub (by omega : 1≤4*k),Nat.cast_one] using hu
  obtain ⟨P,Q,R⟩ := roles hp hq hr hk a b c
  obtain ⟨xp,up⟩ := square_predecessor hp hk op sp P
  obtain ⟨xq,uq⟩ := square_predecessor hq hk oq sq Q
  obtain ⟨xr,ur⟩ := square_predecessor hr hk orr sr R
  have cpq := (Nat.coprime_primes hp hq).mpr pq
  have cpr := (Nat.coprime_primes hp hr).mpr pr
  have cqr := (Nat.coprime_primes hq hr).mpr qr
  have xu := (ZMod.isUnit_iff_coprime (k-1) m).mpr ((up.mul_right uq).mul_right ur)
  have H := hS k (by omega) (by simpa only [Nat.cast_sub (by omega : 1≤k),Nat.cast_one] using xu)
    (joinsquare (cpr.mul_left cqr) (joinsquare cpq xp xq) xr)
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact tensor_scale (show HasMH 0 4 from paley 3 (by decide)) H

#print axioms spectrum
end HadamardThreeSplitPrimes
