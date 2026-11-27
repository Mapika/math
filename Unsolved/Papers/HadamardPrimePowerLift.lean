import Unsolved.Papers.HadamardPrimitiveProjectiveSeed
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Lifting the projective seed parameters from a prime to its powers

The kernel of reduction on units modulo an odd prime power has odd cardinality.
This lifts square roots of units. Raising two lifts of the same unit to the
kernel cardinality gives equal values, allowing us to lift the equation
`x^d (2-x)=1` while keeping the dimension even.
-/

namespace HadamardPrimePowerLift
variable {p : ℕ} [Fact p.Prime] (e : ℕ)
abbrev red := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero e)) (ZMod p)

theorem unit_iff (x : ZMod (p^(e+1))) : IsUnit x ↔ red (p:=p) e x ≠ 0 := by
  let a := x.val
  have hx : (a:ZMod (p^(e+1)))=x := ZMod.natCast_zmod_val _
  rw [← hx,map_natCast,ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out (by omega),
    ne_eq,ZMod.natCast_eq_zero_iff]

private theorem kernel_power (x : (ZMod (p^(e+1)))ˣ)
    (h : red (p:=p) e (x:ZMod (p^(e+1)))=1) : x^(p^e)=1 := by
  let rho := ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero e))
  have hx : x∈rho.ker := Units.ext h
  have eq := Subgroup.card_eq_card_quotient_mul_card_subgroup rho.ker
  have qt := QuotientGroup.quotientKerEquivOfSurjective rho (ZMod.unitsMap_surjective _)
  rw [Nat.card_congr qt.toEquiv] at eq
  simp only [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ (Fact.out : p.Prime),Nat.totient_prime (Fact.out : p.Prime)] at eq
  have hp := (Fact.out : p.Prime).two_le
  have hc : Nat.card rho.ker=p^e := by
    rw [Nat.card_eq_fintype_card]; exact Nat.eq_of_mul_eq_mul_left (by omega : 0<p-1)
      (by simpa only [Nat.mul_comm (p^e)] using eq.symm)
  let y : rho.ker := ⟨x,hx⟩
  have hy : y^Nat.card rho.ker=1 := pow_card_eq_one'
  rw [hc] at hy
  exact congrArg Subtype.val hy

theorem powers_agree (x y : (ZMod (p^(e+1)))ˣ)
    (h : red (p:=p) e (x:ZMod (p^(e+1)))=red (p:=p) e (y:ZMod (p^(e+1)))) :
    x^(p^e)=y^(p^e) := by
  let f := ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero e))
  have he : f x=f y := Units.ext h
  have eq := kernel_power e (x/y) (show ((f (x/y) : (ZMod p)ˣ) : ZMod p)=1 by
    simp only [map_div,he,div_self',Units.val_one])
  rwa [div_pow,div_eq_one] at eq

/-- A unit is a square modulo an odd prime power as soon as its reduction is. -/
theorem square_lift (ho : Odd p) (x : (ZMod (p^(e+1)))ˣ)
    (h : IsSquare (red (p:=p) e (x:ZMod (p^(e+1))))) :
    ∃ v : (ZMod (p^(e+1)))ˣ, x=v^2 := by
  obtain ⟨z,hz⟩ := h
  have hz0 : z≠0 := fun he => ((unit_iff e _).mp x.isUnit) (by simpa [he] using hz)
  obtain ⟨y,hy⟩ := ZMod.unitsMap_surjective (dvd_pow_self p (Nat.succ_ne_zero e)) (Units.mk0 z hz0)
  have hy' : red (p:=p) e (y:ZMod (p^(e+1)))=z := congrArg Units.val hy
  let w := x/y^2
  have hpow := powers_agree e x (y^2) (by
    change red e _ = red e ((y:ZMod (p^(e+1)))^2)
    rw [map_pow,hy',hz,pow_two])
  have hw : w^(p^e)=1 := by simp [w,div_pow,hpow]
  obtain ⟨j,hj⟩ := ho.pow (n:=e)
  refine ⟨y*w^(j+1),?_⟩
  have ht : w^((j+1)*2)=w := by
    calc
      _ = w^(p^e+1) := congrArg (w^·) (by omega)
      _ = _ := (pow_succ w _).trans (by rw [hw,one_mul])
  rw [mul_pow,← pow_mul,ht]
  simp [w]

end HadamardPrimePowerLift
