import Unsolved.Papers.HadamardOddUnitPropagation
import Unsolved.Papers.HadamardPaleyPrimeSeed
import Mathlib.Data.ZMod.Units

/-!
# Selecting an ordinary Paley order in a prescribed square class

For a unit a at an odd modulus m and a positive increment D, we need an
ordinary order 4b with b coprime to D and b/a a square unit modulo m.
The choice between Paley types I and II handles the prime three. At every
other prime where the intended prime representative would vanish, multiplying
b by four moves it to a permissible representative of the same square class.
-/

namespace HadamardPaleyUnitSeed
open HadamardModular

/-- Pick the residue of b and the Paley type simultaneously. -/
theorem adjust {L A : ℕ} (hL : 0<L) (hA : 0<A) :
    ∃ e x : ℕ, (e=2 ∨ e=4) ∧ 0<x ∧ x.Coprime L ∧ (e*(A*x^2)-1).Coprime L := by
  let : NeZero L := ⟨hL.ne'⟩
  let e := if A%3=1 then 2 else 4
  have he : e=2 ∨ e=4 := by simp only [e]; split <;> simp
  have he3 : (e*A)%3≠1 := by rcases he' : A%3 with _|_|k <;> simp_all [e] <;> omega
  let v : ZMod L := 2-((e:ZMod L)*A-1)^L.factorial
  let x := v.val+L
  have hxp : 0<x := by dsimp [x]; omega
  have localTest (p : ℕ) (hp : p.Prime) (hd : p ∣ L) :
      (x:ZMod p)≠0 ∧ (e:ZMod p)*A*(x:ZMod p)^2≠1 := by
    let : Fact p.Prime := ⟨hp⟩
    have hcon : (x:ZMod L) = v := by simp [x]
    have hx : (x:ZMod p) = 2-((e:ZMod p)*A-1)^L.factorial := by
      have h := congrArg (ZMod.castHom hd (ZMod p)) hcon
      simpa only [v,map_natCast,map_sub,map_pow,map_mul,map_ofNat,map_one] using h
    by_cases hbad : (e:ZMod p)*A=1
    · have hp2 : p≠2 := by
        rintro rfl
        have hz : (e:ZMod 2)=0 := (ZMod.natCast_eq_zero_iff e 2).mpr (by omega)
        rw [hz,zero_mul] at hbad
        exact zero_ne_one hbad
      have hp3 : p≠3 := by
        rintro rfl
        exact he3 ((ZMod.natCast_eq_natCast_iff (e*A) 1 3).mp
          (by simpa only [Nat.cast_mul,Nat.cast_one] using hbad))
      have htwo : (2:ZMod p)≠0 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp h))
      have hthree : (3:ZMod p)≠0 := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
        ((ZMod.natCast_eq_zero_iff 3 p).mp h))
      rw [hbad, sub_self, zero_pow (Nat.factorial_pos _).ne', sub_zero] at hx
      refine ⟨hx ▸ htwo, ?_⟩
      rw [hbad,hx]; intro h; apply hthree; linear_combination h
    · obtain ⟨t,ht⟩ := Nat.dvd_factorial (show 0<p-1 by have := hp.two_le; omega)
        (show p-1≤L by have := Nat.le_of_dvd hL hd; omega)
      have ha1 := ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hbad)
      rw [ht,pow_mul,ha1,one_pow] at hx
      have hx1 : (x:ZMod p) = 1 := by linear_combination hx
      rw [hx1,one_pow,mul_one]
      exact ⟨one_ne_zero,hbad⟩
  refine ⟨e,x,he,hxp,?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp hpx hpl
    exact (localTest p hp hpl).1 ((ZMod.natCast_eq_zero_iff x p).mpr hpx)
  · apply Nat.coprime_of_dvd
    intro p hp hpb hpl
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hpb
    have hpos : 1≤e*(A*x^2) := Nat.mul_pos (by omega) (Nat.mul_pos hA (pow_pos hxp 2))
    rw [Nat.cast_sub hpos,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_one] at hz
    exact (localTest p hp hpl).2 (by linear_combination hz)

/-- An ordinary order with prescribed unit square class for its quarter-order
and coprime to a prescribed construction increment. -/
theorem ordinary_for_class {m D : ℕ} (hm : Odd m) (hD : 0<D) (a : (ZMod m)ˣ) :
    ∃ b : ℕ, 0<b ∧ b.Coprime D ∧ HasMH 0 (4*b) ∧
      ∃ s : (ZMod m)ˣ, (b:ZMod m)=(a:ZMod m)*(s:ZMod m)^2 := by
  have hmpos : 0<m := by obtain ⟨i,hi⟩ := hm; omega
  let L := 2*m*D
  have hL : 0<L := by dsimp [L]; positivity
  let : NeZero L := ⟨hL.ne'⟩
  have hLm : m∣L := ⟨2*D, by dsimp [L]; ring⟩
  have hLD : D∣L := dvd_mul_left _ _
  have hL2 : 2∣L := ⟨m*D,by dsimp [L]; ring⟩
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective hLm a
  let A := (u:ZMod L).val+L
  have hA : (A:ZMod L)=u := by simp [A]
  have ha : A.Coprime L := (ZMod.isUnit_iff_coprime A L).mp (hA ▸ u.isUnit)
  have hA' : (A:ZMod m)=a := by
    have eq := congrArg (ZMod.castHom hLm (ZMod m)) hA
    rw [map_natCast] at eq
    exact eq.trans (congrArg Units.val hu)
  obtain ⟨e,x,he,hx,hxc,hprime⟩ := adjust hL (show 0<A by dsimp [A]; omega)
  have hpos : 0<A*x^2 := Nat.mul_pos (by dsimp [A]; omega) (pow_pos hx 2)
  have hc := ha.mul_left (hxc.pow_left 2)
  obtain ⟨b,hb,hr,hH⟩ := HadamardPaleyPrimeSeed.choose_order hL hL2 he hpos
    (Nat.coprime_two_right.mp (hc.of_dvd_right hL2)) hprime
  have hbC : b.Coprime L := hr.gcd_eq.trans hc
  refine ⟨b,hb,hbC.of_dvd_right hLD,hH,ZMod.unitOfCoprime x (hxc.of_dvd_right hLm),?_⟩
  have eq := (ZMod.natCast_eq_natCast_iff b (A*x^2) m).mpr (hr.of_dvd hLm)
  simpa only [Nat.cast_mul,Nat.cast_pow,hA',ZMod.coe_unitOfCoprime] using eq

/-- An ordinary Paley factor can carry an arbitrary prescribed common
divisor g. The remaining factor c has a prescribed square class modulo d. -/
theorem multiple_for_class {g d : ℕ} (hg : 0<g) (hd : 0<d) (a : (ZMod d)ˣ) :
    ∃ c x : ℕ, 0<c ∧ x.Coprime d ∧ (c:ZMod d)=(a:ZMod d)*(x:ZMod d)^2 ∧
      HasMH 0 (4*(g*c)) := by
  let : NeZero d := ⟨hd.ne'⟩
  let A := (a:ZMod d).val+d
  have hA : 0<A := by dsimp [A]; omega
  obtain ⟨e,x,he,hx,hxc,hp⟩ := adjust (Nat.mul_pos hg hd) (Nat.mul_pos hg hA)
  have hb0 : 0<g*(A*x^2) := Nat.mul_pos hg (Nat.mul_pos hA (pow_pos hx 2))
  obtain ⟨b,hb,hr,H⟩ := HadamardPaleyPrimeSeed.choose_order_any (Nat.mul_pos hg hd) he hb0
    (by simpa only [Nat.mul_assoc] using hp)
  have hg0 : g*(A*x^2) ≡ 0 [MOD g] := (dvd_mul_right g _).modEq_zero_nat
  obtain ⟨c,hc⟩ := Nat.modEq_zero_iff_dvd.mp ((hr.of_mul_right d).trans hg0)
  rw [hc] at hr H
  have eq := (ZMod.natCast_eq_natCast_iff c (A*x^2) d).mpr (Nat.ModEq.mul_left_cancel' hg.ne' hr)
  exact ⟨c,x, Nat.pos_of_mul_pos_left (hc ▸ hb), hxc.of_dvd_right (dvd_mul_left d g),
    by simpa [A] using eq,H⟩

#print axioms multiple_for_class
#print axioms ordinary_for_class

end HadamardPaleyUnitSeed
