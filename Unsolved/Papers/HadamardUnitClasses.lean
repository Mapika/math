import Unsolved.Papers.HadamardCoprimeSteps
import Unsolved.Papers.HadamardModularSeeds
import Unsolved.Papers.HadamardSemigroup

/-!
# Multiples of four at a fixed power-of-two modulus

More generally, suppose four divides a positive modulus `m` and the predecessor
of the desired order is a unit modulo `m`. Two prime-character blocks give
increments that are coprime after division by `m`. The inner prime of either
block provides a Paley seed of the desired residue. Taking the maximum of the
class thresholds gives a bound uniform in the order.
-/

namespace HadamardUnitClasses

open HadamardModular

private theorem advance {m u p q a : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p%4=3) (hq4 : q%4=3) (hpq : p*q=1+m*a) (hqu : q ≡ u [MOD m])
    (n : ℕ) (hn : n ≡ u+1 [MOD m]) (H : HasMH m n) : HasMH m (n+m*a) := by
  cases n with
  | zero => exact base_zero _ (by simp)
  | succ n =>
    have hq : (n:ZMod m)=q := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((Nat.ModEq.add_right_cancel' 1 hn).trans hqu.symm)
    have hpair : (p:ZMod m)*q=1 := by rw [← Nat.cast_mul, hpq]; simp
    have hs := prime_character_step m p q hp4 hq4 hpair H hq
    convert hs using 1; omega

/-- The inner prime's residue is the predecessor of the required orders.
The modulus need not be a prime power. -/
theorem eventually_unit_class {m u : ℕ} (hm : 0<m) (hm4 : 4∣m)
    (hu4 : u%4=3) (hu : u.Coprime m) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → n ≡ u+1 [MOD m] → HasMH m n := by
  obtain ⟨p,hpl,hp,hur⟩ := HadamardCoprimeSteps.prime_product_residue m u 1
    (m*(m+1)) hm.ne' hu (by simp)
  have hpu : p*u ≡ 1 [MOD m] := by simpa [Nat.mul_comm] using hur
  have hpm := Nat.coprime_of_mul_modEq_one u hpu
  have hp4 : p%4=3 := by
    have hr : (p*u)%4=1 := hpu.of_dvd hm4
    rw [Nat.mul_mod,hu4] at hr
    omega
  have heven : Even m := by obtain ⟨k,hk⟩ := hm4; exact ⟨2*k,by omega⟩
  obtain ⟨q,Q,a,b,hq,hQ,hqa,hQb,_,_,hab⟩ :=
    HadamardCoprimeSteps.coprime_increments hm heven hp hpl
  have residue (z k : ℕ) (he : p*z=1+m*k) : z ≡ u [MOD m] := by
    have h : p*z ≡ 1 [MOD m] := by simp [he,Nat.ModEq]
    exact Nat.ModEq.cancel_left_of_coprime hpm.symm (h.trans hpu.symm)
  have hqu := residue _ _ hqa
  have hQu := residue _ _ hQb
  have hq4 : q%4=3 := (show q%4=u%4 from hqu.of_dvd hm4).trans hu4
  have hQ4 : Q%4=3 := (show Q%4=u%4 from hQu.of_dvd hm4).trans hu4
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : Fact Q.Prime := ⟨hQ⟩
  exact ⟨_, HadamardSemigroup.coprime_steps hm hab (hqu.add_right 1) (paley q hq4)
    (advance hp4 hq4 hqa hqu) (advance hp4 hQ4 hQb hQu)⟩

/-- A uniform threshold for every multiple of four whose predecessor is a unit
in the fixed residue ring. This includes the zero residue. -/
theorem eventually_unit {m : ℕ} (hm : 0<m) (hm4 : 4∣m) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → 4∣n → IsUnit ((n:ZMod m)-1) → HasMH m n := by
  let allowed (r : Fin m) := r.val%4=0 ∧ IsUnit ((r.val:ZMod m)-1)
  obtain ⟨N,hN⟩ := HadamardSemigroup.finite_class_threshold (P:=HasMH m) hm allowed (by
    intro r ⟨hr4,hr⟩
    by_cases hz : r.val=0
    · exact ⟨0,fun n _ hn => base_zero _ (by
        simpa [hz] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hn)⟩
    have hsub : ((r.val-1:ℕ):ZMod m)=(r.val:ZMod m)-1 := by
      rw [Nat.cast_sub (by omega : 1≤r.val), Nat.cast_one]
    have hu := (ZMod.isUnit_iff_coprime (r.val-1) m).mp (hsub ▸ hr)
    simpa only [Nat.sub_add_cancel (by omega : 1≤r.val)] using
      (eventually_unit_class hm hm4 (u:=r.val-1) (by omega) hu))
  refine ⟨N,fun n hn hn4 hu => hN n hn ⟨?_,?_⟩⟩
  · exact (Nat.mod_mod_of_dvd n hm4).trans (Nat.mod_eq_zero_of_dvd hn4)
  · simpa using hu

/-- For each fixed power of two divisible by four, every sufficiently large
multiple of four admits a modular Hadamard matrix. -/
theorem eventually_power_two (k : ℕ) (hk : 2≤k) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → 4∣n → HasMH (2^k) n := by
  have hm : 0 < 2^k := by positivity
  have hm4 : 4 ∣ 2^k := pow_dvd_pow 2 hk
  obtain ⟨N,hN⟩ := eventually_unit hm hm4
  refine ⟨N,fun n hn hn4 => hN n hn hn4 ?_⟩
  by_cases hz : n=0
  · simp [hz]
  have hsub : ((n-1:ℕ):ZMod (2^k))=(n:ZMod (2^k))-1 := by
    rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  rw [← hsub, ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (by omega : 0<k)]
  omega

#print axioms eventually_unit
#print axioms eventually_power_two

end HadamardUnitClasses
