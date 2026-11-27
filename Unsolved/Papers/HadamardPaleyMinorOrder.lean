import Unsolved.Papers.HadamardPaleyPrimeSeed
import Mathlib.Data.ZMod.Units

/-!
# Choosing the order of an ordinary Hadamard minor

Given an odd modulus m and a quarter-order residue r, choose an
ordinary Paley order 4a such that a and r-a are both units modulo m.
Paley types I and II give different choices at the prime three.
-/

namespace HadamardPaleyMinorOrder
open HadamardModular

private theorem unit_of_local {m : ℕ} [NeZero m] (x : ZMod m)
    (h : ∀ p : ℕ, p.Prime → ∀ hd : p ∣ m, ZMod.castHom hd (ZMod p) x ≠ 0) : IsUnit x := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  apply Nat.coprime_of_dvd
  intro p hp hx hd
  apply h p hp hd
  have eq := congrArg (ZMod.castHom hd (ZMod p)) (ZMod.natCast_zmod_val x)
  rw [← eq,map_natCast]
  exact (ZMod.natCast_eq_zero_iff ..).mpr hx

/-- The same ordinary order meets both unit conditions in any prescribed class. -/
theorem choose_odd {m : ℕ} (hm : Odd m) (r : ℕ) :
    ∃ a : ℕ, 0<a ∧ Odd a ∧ HasMH 0 (4*a) ∧ IsUnit (a : ZMod m) ∧ IsUnit ((r : ZMod m)-a) := by
  have mp : 0<m := by obtain ⟨t,ht⟩ := hm; omega
  let : NeZero m := ⟨mp.ne'⟩
  let e : ℕ := if r%3=1 then 4 else 2
  let w : ℕ := if r%3=1 then (m+1)/2 else 2
  let V : ZMod m := w + (1-(w:ZMod m))*((r:ZMod m)-1)^m.factorial
  let B := V.val+m
  have hB : (B : ZMod m)=V := by simp [B]
  have he : e=2 ∨ e=4 := by simp only [e]; split <;> simp
  have test (p : ℕ) (hp : p.Prime) (hd : p∣m) :
      (B : ZMod p)≠0 ∧ (r:ZMod p)≠B ∧ (e:ZMod p)*B ≠ 1 := by
    let : Fact p.Prime := ⟨hp⟩
    have two : (2:ZMod p)≠0 := by
      intro hz
      have d := (ZMod.natCast_eq_zero_iff 2 p).mp hz
      have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d
      exact hm.not_two_dvd_nat (eq ▸ hd)
    have hv : (B:ZMod p) = w + (1-(w:ZMod p))*((r:ZMod p)-1)^m.factorial := by
      simpa only [V,map_natCast,map_add,map_mul,map_sub,map_one,map_pow] using
        congrArg (ZMod.castHom hd (ZMod p)) hB
    have half : (2:ZMod p)*((m+1)/2 : ℕ)=1 := by
      have eq : 2*((m+1)/2)=m+1 := by obtain ⟨t,ht⟩ := hm; omega
      have eq' := congrArg (fun n : ℕ => (n:ZMod p)) eq
      push_cast at eq'
      simpa only [(ZMod.natCast_eq_zero_iff m p).mpr hd,zero_add] using eq'
    have eq3 : (r:ZMod 3)=1 ↔ r%3=1 := ZMod.natCast_eq_natCast_iff r 1 3
    by_cases bad : (r:ZMod p)=1
    · rw [bad,sub_self,zero_pow (Nat.factorial_pos _).ne',mul_zero,add_zero] at hv
      by_cases h : r%3=1
      · simp only [e,w,if_pos h,Nat.cast_ofNat] at hv ⊢
        rw [hv,bad]
        refine ⟨?_,?_,?_⟩
        · intro hz; rw [hz,mul_zero] at half; exact zero_ne_one half
        · intro h1
          rw [← h1] at half
          exact one_ne_zero (by linear_combination half : (1:ZMod p)=0)
        · intro h1; exact one_ne_zero (by linear_combination h1-2*half : (1:ZMod p)=0)
      · simp only [e,w,if_neg h,Nat.cast_ofNat] at hv ⊢
        rw [hv,bad]
        refine ⟨two,fun h1 => one_ne_zero (by linear_combination -h1 : (1:ZMod p)=0),?_⟩
        intro h1
        have h3 : (3:ZMod p)=0 := by linear_combination h1
        obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp h3)
        exact h (eq3.mp bad)
    · obtain ⟨d,hd'⟩ := Nat.dvd_factorial (show 0<p-1 by have := hp.two_le; omega)
        (show p-1 ≤ m by have := Nat.le_of_dvd mp hd; omega)
      rw [hd',pow_mul,ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr bad),one_pow,mul_one] at hv
      have v1 : (B:ZMod p)=1 := by linear_combination hv
      rw [v1,mul_one]
      refine ⟨one_ne_zero,bad,?_⟩
      by_cases h : r%3=1
      · simp only [e,if_pos h,Nat.cast_ofNat]
        intro h1
        have h3 : (3:ZMod p)=0 := by linear_combination h1
        obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp h3)
        exact bad (eq3.mpr h)
      · simp only [e,if_neg h,Nat.cast_ofNat]
        intro h1
        exact one_ne_zero (by linear_combination h1 : (1:ZMod p)=0)
  have bp : 0<B := by dsimp [B]; omega
  have cop : (e*B-1).Coprime m := by
    apply Nat.coprime_of_dvd
    intro p hp hdiv hd
    have z := (ZMod.natCast_eq_zero_iff (e*B-1) p).mpr hdiv
    rw [Nat.cast_sub (show 1 ≤ e*B by have := Nat.mul_pos (by omega : 0<e) bp; omega),
      Nat.cast_mul,Nat.cast_one] at z
    exact (test p hp hd).2.2 (sub_eq_zero.mp z)
  let B' := if Odd B then B else B+m
  have modB : B'≡B [MOD m] := by
    dsimp [B']; split <;> simp [Nat.ModEq]
  have oddB : Odd B' := by
    dsimp [B']; split
    next h => exact h
    next h => exact (Nat.not_odd_iff_even.mp h).add_odd hm
  have bpos : 0<B' := by dsimp [B']; split <;> omega
  have prime0 : 0<e := by omega
  have eqB := (Nat.ModEq.sub_right (a:=1) (show 1≤e*B' by exact Nat.mul_pos prime0 bpos)
    (show 1≤e*B by exact Nat.mul_pos prime0 bp) (modB.mul_left e))
  have copB : (e*B'-1).Coprime m := eqB.gcd_eq.trans cop
  have oddE : Odd (e*B'-1) := by
    rcases he with h|h <;> rw [h, Nat.odd_iff] <;> omega
  obtain ⟨a,ha,hab,H⟩ := HadamardPaleyPrimeSeed.choose_order_any (by positivity : 0<2*m) he bpos
    ((Nat.coprime_two_right.mpr oddE).mul_right copB)
  have hao : Odd a := Nat.odd_iff.mpr
    ((show a%2=B'%2 from hab.of_mul_right m).trans (Nat.odd_iff.mp oddB))
  have hcast := (ZMod.natCast_eq_natCast_iff a B m).mpr ((hab.of_mul_left 2).trans modB)
  refine ⟨a,ha,hao,H,hcast ▸ ?_,hcast ▸ ?_⟩
  · apply unit_of_local
    intro p hp hd
    simpa using (test p hp hd).1
  · apply unit_of_local
    intro p hp hd
    simpa only [map_sub,map_natCast] using sub_ne_zero.mpr (test p hp hd).2.1

/-- The parity-free interface for odd-part applications. -/
theorem choose {m : ℕ} (hm : Odd m) (r : ℕ) :
    ∃ a : ℕ, 0<a ∧ HasMH 0 (4*a) ∧ IsUnit (a : ZMod m) ∧ IsUnit ((r : ZMod m)-a) := by
  obtain ⟨a,h,_,H,u,v⟩ := choose_odd hm r
  exact ⟨a,h,H,u,v⟩

#print axioms choose_odd
#print axioms choose
end HadamardPaleyMinorOrder
