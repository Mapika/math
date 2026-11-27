import Unsolved.Papers.HadamardOddCompositeSquares

/-!
# Filling finer progressions from a single twice-odd order

Tensor the given matrix by a sufficiently large order congruent to one
modulo the odd modulus. The other CRT condition is imposed on half the
desired order, since the original two-adic valuation is one.
-/
namespace HadamardTwiceOddSeeds
open HadamardModular

theorem seed {m t K z : ℕ} (hm : Odd m) (ho : Odd t) (hK : 0<K)
    (hc : (m*t).Coprime K) (H : HasMH m (2*t)) (hz : z≡2*t [MOD 4*m]) :
    ∃ k : ℕ, 0<k ∧ k≡z [MOD m*(16*K)] ∧ HasMH m k := by
  have mp : 0<m := by obtain ⟨a,ha⟩ := hm; omega
  have tp : 0<t := by obtain ⟨a,ha⟩ := ho; omega
  obtain ⟨mK,tK⟩ := Nat.coprime_mul_iff_left.mp hc
  have m8 : m.Coprime (8*K) := ((Nat.coprime_two_right.mpr hm).pow_right 3).mul_right mK
  have t8 : t.Coprime (8*K) := ((Nat.coprime_two_right.mpr ho).pow_right 3).mul_right tK
  have m16 : m.Coprime (16*K) := ((Nat.coprime_two_right.mpr hm).pow_right 4).mul_right mK
  obtain ⟨v,rfl⟩ : 2 ∣ z := (hz.dvd_iff (show 2∣4*m by exact ⟨2*m,by ring⟩)).mpr
    (dvd_mul_right 2 t)
  let : NeZero (8*K) := ⟨by positivity⟩
  let tunit := ZMod.unitOfCoprime t t8
  let target : ZMod (8*K) := (↑tunit⁻¹:ZMod (8*K))*v
  let a := Nat.chineseRemainder m8 1 target.val
  obtain ⟨B,hB⟩ := HadamardOddCompositeSquares.eventually_unit_squares hm
  let h := a.val + (m*(8*K))*(B+1)
  have above : B+1≤h := (Nat.le_mul_of_pos_left _ (by positivity : 0<m*(8*K))).trans
    (Nat.le_add_left ..)
  have prog : h≡a.val [MOD m*(8*K)] := by simp [h,Nat.ModEq]
  have one := (prog.of_mul_right (8*K)).trans a.property.1
  have h1 : (h:ZMod m)=1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr one
  have h8 : (h:ZMod (8*K))=target := ((ZMod.natCast_eq_natCast_iff ..).mpr
    ((prog.of_mul_left m).trans a.property.2)).trans (ZMod.natCast_zmod_val target)
  have e8 : t*h≡v [MOD 8*K] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul,h8]
    change (tunit:ZMod (8*K))*(↑tunit⁻¹*v)=v
    rw [← mul_assoc,tunit.mul_inv,one_mul]
  have HH := hB h (by omega) (h1 ▸ isUnit_one) (h1 ▸ IsSquare.one)
  refine ⟨(2*t)*h,Nat.mul_pos (by positivity) (by omega),?_,tensor H HH⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul m16).mp
  constructor
  · simpa only [Nat.mul_one] using (one.mul_left (2*t)).trans (by
      simpa only [Nat.mul_one] using (hz.of_mul_left 4).symm)
  · simpa only [← Nat.mul_assoc] using e8.mul_left' 2

#print axioms seed
end HadamardTwiceOddSeeds
