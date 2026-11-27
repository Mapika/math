import Unsolved.Papers.HadamardSingularSquareSeed

/-!
# Modular Hadamard seeds in square classes with a coprime auxiliary period

At the odd part of the auxiliary period prescribe a unit root. The odd
root-seed theorem then gives an order coprime to the whole period. Its
inverse modulo that period determines the class of the final tensor factor.
-/

namespace HadamardSquareProgressionSeed
open HadamardModular

/-- Any square class at the odd modulus and any class at a coprime
positive period occur together at arbitrarily large orders. -/
theorem arbitrarily_large {m L n : ℕ} (hm : Odd m) (hL : 0 < L)
    (hc : m.Coprime L) (hs : IsSquare (n : ZMod m)) (bound : ℕ) :
    ∃ k : ℕ, bound < k ∧ k ≡ n [MOD m*L] ∧ HasMH m k := by
  have mpos : 0 < m := by obtain ⟨z,hz⟩ := hm; omega
  let : NeZero m := ⟨mpos.ne'⟩
  let : NeZero L := ⟨hL.ne'⟩
  obtain ⟨j,b,ob,fac⟩ := Nat.exists_eq_two_pow_mul_odd hL.ne'
  have cbd : b ∣ L := fac ▸ dvd_mul_left b _
  obtain ⟨x,hx⟩ := hs
  let root := Nat.chineseRemainder (hc.of_dvd_right cbd) x.val 1
  obtain ⟨t,ot,ht,HT⟩ := HadamardSingularSquareSeed.root_seed (hm.mul ob) root.val
  have eq := (ZMod.natCast_eq_natCast_iff ..).mp ht
  have tm : (t:ZMod m) = x := by
    exact ((ZMod.natCast_eq_natCast_iff ..).mpr ((eq.of_mul_right b).trans root.property.1)).trans
      (ZMod.natCast_zmod_val x)
  have tb : t ≡ 1 [MOD b] := (eq.of_mul_left m).trans root.property.2
  have tu : t.Coprime L := by
    rw [fac]
    exact ((Nat.coprime_two_right.mpr ot).pow_right j).mul_right
      (by simpa [Nat.Coprime] using tb.gcd_eq)
  have tpos : 0 < t := by obtain ⟨z,hz⟩ := ot; omega
  let U := ZMod.unitOfCoprime (t*t) (tu.mul_left tu)
  let target : ZMod L := (↑U⁻¹:ZMod L) * n
  let a := Nat.chineseRemainder hc 1 target.val
  obtain ⟨B,hB⟩ := HadamardOddCompositeSquares.eventually_unit_squares hm
  let h := a.val + (m*L)*(B+bound+1)
  have hab : h ≡ a.val [MOD m*L] := by simp [h,Nat.ModEq]
  have hm1 : (h:ZMod m) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr
      ((hab.of_mul_right L).trans a.property.1)
  have hLt : (h:ZMod L) = target :=
    ((ZMod.natCast_eq_natCast_iff ..).mpr ((hab.of_mul_left m).trans a.property.2)).trans
      (ZMod.natCast_zmod_val target)
  have habove : B+bound+1 ≤ h :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0<m*L)).trans (Nat.le_add_left ..)
  have HH := hB h (by omega) (hm1 ▸ isUnit_one) (hm1 ▸ IsSquare.one)
  obtain ⟨A,signA,gramA⟩ := (hasMH_iff_integer _ _).mp HT
  have div : m ∣ m*b := dvd_mul_right m b
  have HTm : HasMH m (t*t) := (hasMH_iff_integer _ _).mpr
    ⟨A,signA,fun i j => (gramA i j).of_dvd (by exact_mod_cast div)⟩
  refine ⟨(t*t)*h,lt_of_lt_of_le (by omega : bound<h)
    (Nat.le_mul_of_pos_left _ (by positivity)),?_,tensor HTm HH⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
  constructor
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast; rw [tm,hm1,mul_one,hx]
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul,hLt]
    change (U:ZMod L)*((↑U⁻¹:ZMod L)*n) = n
    rw [← mul_assoc,U.mul_inv,one_mul]

theorem seed {m L n : ℕ} (hm : Odd m) (hL : 0 < L)
    (hc : m.Coprime L) (hs : IsSquare (n : ZMod m)) :
    ∃ k : ℕ, 0 < k ∧ k ≡ n [MOD m*L] ∧ HasMH m k :=
  arbitrarily_large hm hL hc hs 0

#print axioms arbitrarily_large
#print axioms seed
end HadamardSquareProgressionSeed
