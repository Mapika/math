import Unsolved.Papers.HadamardOddCompositeSquares
import Unsolved.Papers.HadamardWilsonGeometry
import Unsolved.Papers.HadamardWilsonBlock

/-!
STATUS: PARTIAL

# A Wilson–Brouwer increment at composite moduli

Brouwer constructs symmetric designs for every odd prime power and every
positive exponent (https://ir.cwi.nl/pub/6553/6553D.pdf). The imported
geometry and signed block construct the prime-field case used here. Multiplying
the pair intersection by four avoids division by two in an even residue ring.
-/

namespace HadamardWilsonBrouwer
open HadamardModular HadamardProjectiveDesign
open scoped BigOperators

private theorem dimension {M q : ℕ} [NeZero M] (hu : IsUnit (q:ZMod M)) :
    ∃ s : ℕ, (pointsOfRank q (s+2):ZMod M)=0 ∧ (q:ZMod M)^(s+2)=1 := by
  obtain ⟨d,hd,hw,hp⟩ := HadamardOddCompositeSquares.block_dimension hu.unit
  rw [hu.unit_spec] at hw hp
  refine ⟨d+d-2,?_,?_⟩ <;> rw [show d+d-2+2=d+d by omega]
  · unfold pointsOfRank
    push_cast
    rw [Finset.sum_range_add]
    simp only [pow_add,← Finset.mul_sum,hw,mul_zero,add_zero]
  · rw [pow_add,hp,one_mul]

/-- Subject only to the classical incidence input, every class with
invertible half-order predecessor has a positive quarter-order step. -/
theorem step_of_incidence (design : ∀ q s : ℕ, q.Prime → q%4=3 → Incidence q (s+2))
    {m k : ℕ} (hm : Odd m) (hk : 0<k) (hc : (2*k-1).Coprime m) :
    ∃ T : ℕ, 0<T ∧ m∣T ∧ ∀ n : ℕ, n≡4*k [MOD 4*m] →
      HasMH (4*m) n → HasMH (4*m) (n+4*T) := by
  classical
  let M := 4*m
  have hmpos : 0<m := by obtain ⟨j,hj⟩ := hm; omega
  let : NeZero M := ⟨by dsimp [M]; positivity⟩
  let a := 2*k-1
  have ha : a+1=2*k := by dsimp [a]; omega
  have hau : IsUnit (a:ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr hc
  obtain ⟨q,hq,hprime,h4,hq'⟩ := HadamardOddUnitPropagation.prime_three hm hau.unit⁻¹ 2
  have hcop4 : q.Coprime 4 := (show q ≡ 3 [MOD 4] from h4).gcd_eq.trans (by decide)
  have hcopm : q.Coprime m := (ZMod.isUnit_iff_coprime q m).mp (hq' ▸ hau.unit⁻¹.isUnit)
  have hqu : IsUnit (q:ZMod M) := (ZMod.isUnit_iff_coprime q M).mpr (hcop4.mul_right hcopm)
  have hmodm : q*a ≡ 1 [MOD m] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [Nat.cast_mul,Nat.cast_one,hq',hau.unit_spec] using hau.unit.inv_mul
  have hmod2 : q*a ≡ 1 [MOD 2] := by
    change q*a%2=1
    rw [Nat.mul_mod,show q%2=1 by omega,show a%2=1 by omega]
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr hm)).mp ⟨hmod2,hmodm⟩
  have scaled : (2:ZMod M)*((q:ZMod M)*(a:ZMod M))=2 := by
    have h : 2*(q*a) ≡ 2*1 [MOD M] := by
      simpa only [M,← Nat.mul_assoc] using hboth.mul_left' 2
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr h
  obtain ⟨s,hw,hpow⟩ := dimension hqu
  let w := pointsOfRank q (s+2)
  let D := 2*q*w
  have hwpos : 0<w := by
    change 0< ∑ i ∈ Finset.range (s+2),q^i
    rw [Finset.sum_range_succ]; positivity
  have hDpos : 0<D := by dsimp [D]; positivity
  have hD0 : (D:ZMod M)=0 := by dsimp [D,w]; push_cast; rw [hw,mul_zero]
  obtain ⟨j,hj⟩ := (ZMod.natCast_eq_zero_iff ..).mp hD0
  refine ⟨m*j,by dsimp [M] at hj; nlinarith, dvd_mul_right _ _,?_⟩
  intro n hn H
  have hn' := (ZMod.natCast_eq_natCast_iff n (4*k) M).mpr hn
  obtain ⟨A,hs,hrow,hpair⟩ := design q s hprime h4
  let B (i t : Fin (1+D)) : ZMod M := A i t
  have card : (Fintype.card (Fin (1+D)) : ZMod M)=1 := by simp [hD0]
  have bs (i t) : B i t=0 ∨ B i t=1 := by rcases hs i t with e|e <;> simp [B,e]
  have br (i) : ∑ t,B i t=1 := by
    have e := congrArg (fun z : ℤ => (z:ZMod M)) (hrow i)
    simpa [B,hpow] using e
  have bp (i j) (hij : i≠j) :
      4*(∑ t,B i t*B j t)=4-(n:ZMod M) := by
    have e := congrArg (fun z : ℤ => (z:ZMod M)) (hpair i j hij)
    push_cast at e
    change (2:ZMod M)*(∑ t,B i t*B j t)=(q:ZMod M)^(s+1)*(q-1) at e
    have hps : (2:ZMod M)*(q:ZMod M)^(s+1)=2*(a:ZMod M) := by
      apply hqu.mul_right_cancel
      calc _ = 2*(q:ZMod M)^(s+2) := by rw [pow_succ (q:ZMod M) (s+1),mul_assoc]
           _ = 2 := by rw [hpow,mul_one]
           _ = _ := by simpa only [mul_assoc,mul_comm (a:ZMod M)] using scaled.symm
    have eqpow := hpow
    rw [pow_succ (q:ZMod M) (s+1)] at eqpow
    have ha' := congrArg (fun z : ℕ => (z:ZMod M)) ha
    push_cast at ha' hn'
    linear_combination 2*e+2*eqpow-hps-2*ha'+hn'
  cases n with
  | zero => exact base_zero _ (by
      change ((0+4*(m*j):ℕ):ZMod M)=0
      rw [show 0+4*(m*j)=D by dsimp [M] at hj; nlinarith, hD0])
  | succ n =>
    have h := extend H B bs br (fun i j h => bp i j h) card
    rw [Fintype.card_fin] at h
    convert h using 1
    dsimp [M] at hj
    nlinarith

/-- The classical design in the field and dimensions used by the extension. -/
theorem incidence_exists (q s : ℕ) (hp : q.Prime) (h4 : q%4=3) : Incidence q (s+2) := by
  let : Fact q.Prime := ⟨hp⟩
  exact incidence_of_geometry h4 (geometry q s (by omega))

/-- A positive class-preserving increment constructed from an actual design. -/
theorem step {m k : ℕ} (hm : Odd m) (hk : 0<k) (hc : (2*k-1).Coprime m) :
    ∃ T : ℕ, 0<T ∧ m∣T ∧ ∀ n : ℕ, n≡4*k [MOD 4*m] →
      HasMH (4*m) n → HasMH (4*m) (n+4*T) :=
  step_of_incidence incidence_exists hm hk hc

#print axioms incidence_exists
#print axioms step
#print axioms step_of_incidence
end HadamardWilsonBrouwer
