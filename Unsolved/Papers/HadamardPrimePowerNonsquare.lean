import Unsolved.Papers.HadamardPrimePowerLift
import Unsolved.Papers.HadamardPrimeAsymptotic
import Unsolved.Papers.HadamardOddUnitPropagation

/-!
# Nonsquare even seeds at odd prime-power moduli

Lift the equation for the prime-field projective construction to the full
coefficient ring. The conference and incidence matrices are defined over
independent prime fields. The classes 3, 5 and 7 modulo eight also admit the
elementary constructions described in the prime-modulus proof.
-/
namespace HadamardPrimePowerNonsquare
open HadamardProjectiveDesign HadamardModular HadamardPrimePowerLift
open scoped BigOperators HadamardProjectiveDesign
variable {p : ℕ} [Fact p.Prime] (e : ℕ)

/-- Lift a prime-field balance equation to a unit at the full prime power. -/
theorem lifted_dimension (c : (ZMod p)ˣ) (d : ℕ) (he : Even d)
    (h : (c:ZMod p)^d*(2-c)=1) :
    ∃ D : ℕ, Even D ∧ ∃ x : (ZMod (p^(e+1)))ˣ,
      red e (x:ZMod (p^(e+1)))=c ∧ (x:ZMod (p^(e+1)))^D*(2-x)=1 := by
  obtain ⟨y,hy⟩ := ZMod.unitsMap_surjective (dvd_pow_self p (Nat.succ_ne_zero e)) c
  have hy' : red e (y:ZMod (p^(e+1)))=c := congrArg Units.val hy
  let D := d*p^e
  let a := y^D
  have ha : red e (a:ZMod (p^(e+1)))=(c:ZMod p)^d := by
    change red e ((y:ZMod (p^(e+1)))^(d*p^e))=_
    rw [map_pow,hy',pow_mul,ZMod.pow_card_pow]
  have ha' : red e (↑a⁻¹:ZMod (p^(e+1)))=2-c := by
    apply mul_left_cancel₀ (pow_ne_zero d c.ne_zero)
    rw [h,← ha,← map_mul,a.mul_inv,map_one]
  let t : ZMod (p^(e+1)) := 2-↑a⁻¹
  have ht : red e t=c := by dsimp only [t]; rw [map_sub,map_ofNat,ha']; ring
  let x := ((unit_iff e t).mpr (ht ▸ c.ne_zero)).unit
  have hx : (x:ZMod (p^(e+1)))=t := IsUnit.unit_spec _
  refine ⟨D,he.mul_right _,x,hx ▸ ht,?_⟩
  have hp := powers_agree e x y (by rw [hx,ht,hy'])
  have hd : x^D=a := by
    change x^(d*p^e)=y^(d*p^e)
    rw [Nat.mul_comm d (p^e),pow_mul,pow_mul,hp]
  have eq : (x:ZMod (p^(e+1)))^D=(a:ZMod (p^(e+1))) := congrArg Units.val hd
  rw [eq,hx,show 2-t=(↑a⁻¹:ZMod (p^(e+1))) by dsimp [t]; ring,a.mul_inv]

private theorem projective_seed (hp8 : p%8=1) :
    ∃ n : ℕ, n%4=2 ∧ ¬ IsSquare (n:ZMod p) ∧ HasMH (p^(e+1)) n := by
  classical
  let M := p^(e+1)
  have hp := (Fact.out : p.Prime)
  have hp2 : 2<p := by have := hp.two_le; omega
  have ho : Odd M := (hp.odd_of_ne_two (by omega)).pow
  obtain ⟨c,hc,hcs,hn⟩ := HadamardPrimitiveRoot.exists_primitive_square_shift hp8
  have hns := HadamardPrimitiveProjectiveSeed.primitive_nonsquare hp2 c hc
  have hc1 : (c:ZMod p)≠1 := fun h => hns (h ▸ IsSquare.one)
  obtain ⟨d,_,he,hd⟩ := HadamardPrimitiveProjectiveSeed.dimension hp2 c hc hn hcs
  obtain ⟨D,hD,x,hxc,hh⟩ := lifted_dimension e c d he (by rw [hd,inv_mul_cancel₀ hn])
  let a := x^D
  have hxa : (x:ZMod M)^D=↑a := rfl
  have hax : (a:ZMod M)*(2-x)=1 := hh
  have hai : (↑a⁻¹:ZMod M)=2-x := a.isUnit.mul_left_cancel (a.mul_inv.trans hax.symm)
  let b := a⁻¹*x⁻¹
  obtain ⟨t,_,ht,ht4,htx⟩ := HadamardOddUnitPropagation.prime_mod_four ho x (by decide : Nat.Coprime 1 4) 2
  obtain ⟨q,_,hq,hq4,hqb⟩ := HadamardOddUnitPropagation.prime_mod_four ho b (by decide : Nat.Coprime 1 4) 2
  have ht4' : t%4=1 := ht4
  have hq4' : q%4=1 := hq4
  let : Fact t.Prime := ⟨ht⟩
  let : Fact q.Prime := ⟨hq⟩
  have hxu : IsUnit ((x:ZMod M)-1) := (unit_iff e _).mpr (by rw [map_sub,map_one,hxc]; exact sub_ne_zero.mpr hc1)
  have hk : (pointsOfRank t D:ZMod M)=a := by
    apply hxu.mul_right_cancel
    simp only [pointsOfRank,Nat.cast_sum,Nat.cast_pow,htx,geom_sum_mul]
    rw [hxa]; linear_combination hax
  let v := pointsOfRank t (D+1)
  have hv : (v:ZMod M)=2*a := by simp [v,pointsOfRank,Finset.sum_range_succ] at hk ⊢; rw [hk,htx,hxa]; ring
  have qx : (q:ZMod M)*(x:ZMod M)=2-x := by simp [hqb,b,mul_assoc,hai]
  have param : (q:ZMod M)*((v:ZMod M)-1)=1 := by
    rw [hv]
    calc
      _ = (q:ZMod M)*((a:ZMod M)*x) := by linear_combination (q:ZMod M)*hax
      _ = 1 := by rw [mul_left_comm, qx, hax]
  obtain ⟨sg,gr⟩ := paley_projective_block (F:=ZMod t) (d:=D) (ZMod q) (ZMod M)
    (by rw [ZMod.ringChar_zmod_n]; omega) (by simpa [hk] using hv.symm) (by simpa using param)
  let B := HadamardCharacterBlock.block (HadamardConferenceBlock.paley (ZMod q) (ZMod M))
    (HadamardConferenceBlock.signed (incidence (ZMod t) D (ZMod M)))
  have H : IsMH B := ⟨sg,fun i j hij => by simpa [hij] using gr i j⟩
  refine ⟨(q+1)*v,?_,?_,by simpa [v,point_count] using hasMH_of_fintype H⟩
  · have e2 := HadamardPrimitiveProjectiveSeed.size_mod_two (show t%2=1 by omega) (D+1)
    obtain ⟨j,hj⟩ := hD
    change v%2=(D+1)%2 at e2
    rw [Nat.mul_mod,show (q+1)%4=2 by omega]; omega
  · have r1 := congrArg (red e) qx
    have r2 := congrArg (red e) hax
    have r3 := congrArg (red e) hv
    simp only [map_mul,map_natCast,map_ofNat,map_sub,map_one,hxc] at r1 r2 r3
    have ha : red e (a:ZMod M)=(2-(c:ZMod p))⁻¹ := by
      apply mul_right_cancel₀ hn; rw [r2,inv_mul_cancel₀ hn]
    have eq : (((q+1)*v:ℕ):ZMod p)=4/((2-(c:ZMod p))*c) := by
      push_cast
      rw [r3,ha]
      field_simp [hn,c.ne_zero]
      linear_combination 2*r1
    intro hs
    rw [eq] at hs
    have h4 : (4:ZMod p)≠0 := by
      change ((4:ℕ):ZMod p)≠0
      exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff ..).mp h)
    have expr : (c:ZMod p)=4/((2-c)*(4/((2-c)*c))) := by field_simp [hn,c.ne_zero,h4]
    exact hns (expr ▸ (show IsSquare (4/((2-(c:ZMod p))*(4/((2-c)*c)))) from
      (show IsSquare (4:ZMod p) from ⟨2,by ring⟩).div (hcs.mul hs)))

/-- Every odd prime power has a modular matrix of order two modulo four
whose reduction modulo the underlying prime is nonsquare. -/
theorem nonsquare_seed (ho : Odd p) :
    ∃ n : ℕ, n%4=2 ∧ ¬ IsSquare (n:ZMod p) ∧ HasMH (p^(e+1)) n := by
  let M := p^(e+1)
  have hp := (Fact.out : p.Prime)
  have hn2 : p≠2 := ho.ne_two_of_dvd_nat dvd_rfl
  have evenCases : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by obtain ⟨j,h⟩ := ho; omega
  rcases evenCases with h|h|h|h
  · exact projective_seed e h
  · exact ⟨2,rfl,fun hs => by have := (ZMod.exists_sq_eq_two_iff hn2).mp hs; omega,
      HadamardEvenSeed.order_two M⟩
  · exact ⟨2,rfl,fun hs => by have := (ZMod.exists_sq_eq_two_iff hn2).mp hs; omega,
      HadamardEvenSeed.order_two M⟩
  · have hm : Odd M := ho.pow
    have un : IsUnit (-5:ZMod M) := (unit_iff e _).mpr (by
      simp only [map_neg,map_ofNat,neg_ne_zero]
      change ((5:ℕ):ZMod p) ≠ 0
      exact fun hh => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff ..).mp hh))
    obtain ⟨t,_,ht,ht4,htr⟩ := HadamardOddUnitPropagation.prime_mod_four hm (-1) (by decide : Nat.Coprime 1 4) 2
    obtain ⟨q,_,hq,hq4,hqr⟩ := HadamardOddUnitPropagation.prime_three hm un.unit 2
    have ht4' : t%4=1 := ht4
    let : Fact t.Prime := ⟨ht⟩
    let : Fact q.Prime := ⟨hq⟩
    have et : (t:ZMod M)= -1 := by simpa using htr
    have eq : (q:ZMod M)= -5 := hqr.trans un.unit_spec
    refine ⟨q+(1+t+t^2),?_,?_,HadamardEvenSeed.plane_extension et eq hq4⟩
    · have hsq : t^2%4=1 := by rw [Nat.pow_mod,ht4']
      omega
    · have ev : ((q+(1+t+t^2):ℕ):ZMod M)= -4 := by push_cast; rw [et,eq]; ring
      have ep := congrArg (red e) ev
      simp only [map_natCast,map_neg,map_ofNat] at ep
      rw [ep]
      rintro ⟨a,ha⟩
      have htwo : (2:ZMod p)≠0 := by
        change ((2:ℕ):ZMod p)≠0
        exact fun hh => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff ..).mp hh)
      have hsq : IsSquare (-1:ZMod p) := ⟨a/2,by field_simp; linear_combination ha⟩
      have := ZMod.exists_sq_eq_neg_one_iff.mp hsq
      omega

#print axioms nonsquare_seed
end HadamardPrimePowerNonsquare
