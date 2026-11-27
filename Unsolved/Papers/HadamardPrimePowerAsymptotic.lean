import Unsolved.Papers.HadamardSquareSeed
import Unsolved.Papers.HadamardEvenSeed
import Unsolved.Papers.HadamardTensorScale
import Unsolved.Papers.HadamardOddUnitPropagation
import Unsolved.Papers.HadamardUnitClasses
import Mathlib.NumberTheory.Multiplicity

/-!
# Asymptotic modular Hadamard existence at odd prime powers

For a fixed odd prime power, a singular order has 4k ≡ 1 modulo p. At the
half-order 2k the predecessor is a unit. When k is odd we use twice an
affine-plane prime square as a seed there. The square root of k lifts by the
classical lifting-the-exponent lemma.
-/

namespace HadamardPrimePowerAsymptotic

open HadamardModular
open scoped BigOperators

/-- If 4k ≡ 1 mod p, then k is a unit square modulo every power of the odd
prime p. Dirichlet lets us choose its square root to be a large odd prime. -/
private theorem prime_square {p k : ℕ} (hp : p.Prime) (hodd : Odd p)
    (e : ℕ) (hk : 4*k ≡ 1 [MOD p]) :
    ∃ t > p^e, t.Prime ∧ Odd t ∧ t*t ≡ k [MOD p^e] := by
  let x := 4*k
  have hpos : 0 < x := by
    by_contra! hz
    have : 0 ≡ 1 [MOD p] := (show x=0 by omega) ▸ hk
    exact hp.not_dvd_one ((Nat.modEq_zero_iff_dvd).mp this.symm)
  have hx : ¬p ∣ x := fun h => hp.not_dvd_one
    (Nat.modEq_zero_iff_dvd.mp (hk.symm.trans h.modEq_zero_nat))
  have hpow : x^(p^e) ≡ 1 [MOD p^e] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hpos)).mpr
    rw [pow_dvd_iff_le_emultiplicity]
    have h := Nat.emultiplicity_pow_sub_pow hp hodd
      (y:=1) (x:=x) hk.symm.dvd' hx (p^e)
    rw [one_pow, hp.emultiplicity_pow_self] at h
    rw [h]
    exact le_add_self
  obtain ⟨j,hj⟩ := hodd.pow (n:=e)
  let w := 2*k*x^j
  have hroot : w*w ≡ k [MOD p^e] := by
    have he : w*w = k*x^(2*j+1) := by dsimp [w,x]; rw [pow_succ,pow_mul',sq]; ring
    rw [he, ← hj]
    simpa using hpow.mul_left k
  have hcop : w.Coprime p := by
    have hc : x.Coprime p := (hp.coprime_iff_not_dvd.mpr hx).symm
    have hsmall : 2*k ∣ x := ⟨2,by dsimp [x]; ring⟩
    exact (hc.of_dvd_left hsmall).mul_left (hc.pow_left j)
  obtain ⟨t,ht,htp,htres⟩ := Nat.forall_exists_prime_gt_and_modEq (p^e+2)
    (pow_ne_zero e hp.ne_zero) (hcop.pow_right e)
  exact ⟨t, by omega, htp, htp.odd_of_ne_two (by omega), (htres.mul htres).trans hroot⟩

/-- At even order, an integer sign matrix orthogonal modulo an odd modulus
is also orthogonal modulo twice that modulus, by parity of each row product. -/
theorem even_modulus_lift {m n : ℕ} (hm : Odd m) (hn : Even n) (H : HasMH m n) :
    HasMH (2*m) n := by
  obtain ⟨A,hs,hg⟩ := (hasMH_iff_integer m n).mp H
  refine (hasMH_iff_integer _ _).mpr ⟨A,hs,fun i j => ?_⟩
  have hcop : (2:ℕ).Coprime m := Nat.coprime_two_left.mpr hm
  have hpar (i j : Fin n) : (A i j : ZMod 2) = 1 := by
    rcases hs i j with h|h <;> rw [h] <;> decide
  have hn' : (n : ZMod 2) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp hn)
  have hh : (A*A.transpose) i j ≡ (if i=j then (n:ℤ) else 0) [ZMOD 2] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
    simp [Matrix.mul_apply, hpar, hn', apply_ite Int.cast]
  rw [Nat.cast_mul]
  exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop)).mp ⟨hh,hg i j⟩

private theorem singular_half_seed {p k : ℕ} (hp : p.Prime) (hodd : Odd p)
    (e : ℕ) (hk : 4*k ≡ 1 [MOD p]) (hu : IsUnit ((2*k:ℕ) - 1 : ZMod (p^e))) :
    ∃ s : ℕ, s ≡ 2*k [MOD 4*p^e] ∧ HasMH (p^e) s := by
  by_cases hfour : 4 ∣ 2*k
  · exact HadamardOddUnitPropagation.paley_seed (hodd.pow (n:=e)) hfour hu
  obtain ⟨t,ht,htp,hto,hres⟩ := prime_square hp hodd e hk
  let : Fact t.Prime := ⟨htp⟩
  have hmod : 2*(t*t) ≡ 2*k [MOD 4] := by
    obtain ⟨a,ha⟩ := hto.mul hto
    change _ % 4 = _ % 4
    omega
  have hc : (4:ℕ).Coprime (p^e) :=
    ((Nat.coprime_two_left.mpr hodd).pow_left 2).pow_right e
  exact ⟨2*(t*t), (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hmod,hres.mul_left 2⟩,
    tensor (HadamardEvenSeed.order_two _) (HadamardSquareSeed.of_odd_prime (hodd.pow (n:=e)) ht hto)⟩

/-- For every fixed odd prime power, all sufficiently large multiples of
four admit sign matrices orthogonal even modulo four times that prime power. -/
theorem eventually_four_prime_power {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (e : ℕ) (he : 0 < e) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → 4 ∣ n → HasMH (4*p^e) n := by
  have hmpos : 0 < p^e := pow_pos hp.pos _
  obtain ⟨B,hB⟩ := HadamardUnitClasses.eventually_unit
    (m:=4*p^e) (by positivity) (dvd_mul_right _ _)
  obtain ⟨T,hT⟩ := HadamardOddUnitPropagation.uniform_seed_threshold (hodd.pow (n:=e))
  refine ⟨max B (2*T+4), ?_⟩
  rintro _ hbound ⟨k,rfl⟩
  have hpos : 0 < k := by omega
  by_cases hx : p ∣ 4*k-1
  · have horig : 4*k ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' (by omega : 1≤4*k)).mpr hx).symm
    have hhalf : ¬ p ∣ 2*k-1 := by
      intro h
      have hh := ((Nat.modEq_iff_dvd' (by omega : 1≤2*k)).mpr h).symm.mul_left 2
      have hz : 1 ≡ 2 [MOD p] := horig.symm.trans (by convert hh using 1; ring)
      exact hp.not_dvd_one hz.dvd'
    have hu : IsUnit ((2*k:ℕ) - 1 : ZMod (p^e)) := by
      have hh := (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).mpr hhalf
      simpa only [Nat.cast_sub (by omega : 1 ≤ 2*k),Nat.cast_one] using hh
    have half := hT (2*k) (by omega) hu (singular_half_seed hp hodd e horig hu)
    have lifted := tensor_scale (HadamardEvenSeed.order_two 0)
      (even_modulus_lift (hodd.pow (n:=e)) (by exact ⟨k,by omega⟩) half)
    convert lifted using 1 <;> ring
  · apply hB (4*k) (by omega) (dvd_mul_right _ _)
    have hc : (4*k-1).Coprime p := (hp.coprime_iff_not_dvd.mpr hx).symm
    have htwo : (4*k-1).Coprime 2 := Nat.coprime_two_right.mpr (by exact ⟨2*k-1, by omega⟩)
    have hfour : (4*k-1).Coprime 4 := htwo.pow_right 2
    have hunit := (ZMod.isUnit_iff_coprime (4*k-1) (4*p^e)).mpr
      (hfour.mul_right (hc.pow_right e))
    simpa only [Nat.cast_sub (by omega : 1 ≤ 4*k),Nat.cast_one] using hunit

/-- Integer formulation. The threshold works simultaneously for all divisors
of 4p^e, in particular for p^e, 2p^e and 4p^e. -/
theorem integer_matrices {p : ℕ} (hp : p.Prime) (hodd : Odd p) (e : ℕ) (he : 0<e) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → 4 ∣ n →
      ∃ H : Matrix (Fin n) (Fin n) ℤ,
        (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ d : ℕ, d ∣ 4*p^e → ∀ i j,
          (H * H.transpose) i j ≡ (if i=j then (n:ℤ) else 0) [ZMOD d] := by
  obtain ⟨B,hB⟩ := eventually_four_prime_power hp hodd e he
  refine ⟨B, fun n hn h4 => ?_⟩
  obtain ⟨H,hs,hg⟩ := (hasMH_iff_integer _ _).mp (hB n hn h4)
  exact ⟨H,hs,fun _ hd i j => (hg i j).of_dvd (by exact_mod_cast hd)⟩

#print axioms even_modulus_lift
#print axioms eventually_four_prime_power
#print axioms integer_matrices

end HadamardPrimePowerAsymptotic
