import Unsolved.Papers.HadamardProjectiveDesign
import Unsolved.Papers.HadamardModularExtension
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.ChineseRemainder

/-!
# A nonsquare modular Hadamard seed from a primitive unit

Given a primitive unit `c` in an odd prime field for which `2-c` is a
nonzero square, choose a positive even dimension `d` with
`c^d = (2-c)⁻¹`. Dirichlet's theorem supplies the two prime fields for the
projective incidence design and the bordered conference matrix. The
resulting order is two modulo four and nonsquare in the coefficient field.
This is the geometric seed in the proof of Kuperberg's Conjecture 5.1.
-/

namespace HadamardPrimitiveProjectiveSeed

open HadamardProjectiveDesign
open scoped BigOperators HadamardProjectiveDesign

variable {ℓ : ℕ} [Fact ℓ.Prime]

private theorem prime_one_mod_four (hℓ : 2 < ℓ) (x : ZMod ℓ) (hx : x ≠ 0) :
    ∃ p : ℕ, p > 2 ∧ p.Prime ∧ p % 4 = 1 ∧ (p : ZMod ℓ) = x := by
  have h₂ : (2 : ℕ).Coprime ℓ :=
    (Nat.coprime_primes Nat.prime_two (Fact.out : ℓ.Prime)).mpr (by omega)
  have h₄ : (4 : ℕ).Coprime ℓ := Nat.coprime_mul_iff_left.mpr ⟨h₂,h₂⟩
  let z := Nat.chineseRemainder h₄ 1 x.val
  have hz4 : (z : ℕ).Coprime 4 := z.property.1.gcd_eq.trans (by decide)
  have hzx : (z : ℕ).Coprime ℓ := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr z.property.2,ZMod.natCast_zmod_val]
    exact isUnit_iff_ne_zero.mpr hx
  obtain ⟨p,hgt,hp,h⟩ := Nat.forall_exists_prime_gt_and_modEq 2
    (by positivity : 4*ℓ ≠ 0) (hz4.mul_right hzx)
  refine ⟨p,hgt,hp,((h.of_mul_right ℓ).trans z.property.1 : p ≡ 1 [MOD 4]),?_⟩
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((h.of_mul_left 4).trans z.property.2)

theorem primitive_nonsquare (hℓ : 2 < ℓ) (c : (ZMod ℓ)ˣ) (hc : orderOf c = ℓ-1) :
    ¬IsSquare (c : ZMod ℓ) := by
  intro hs
  have hp := (FiniteField.isSquare_iff (F := ZMod ℓ)
    (by rw [ZMod.ringChar_zmod_n]; omega) c.ne_zero).mp hs
  have he : c^(ℓ/2) = 1 := Units.ext (by simpa using hp)
  have hdiv := orderOf_dvd_of_pow_eq_one he
  rw [hc] at hdiv
  have := Nat.le_of_dvd (by omega : 0 < ℓ/2) hdiv
  omega

theorem dimension (hℓ : 2 < ℓ) (c : (ZMod ℓ)ˣ) (hc : orderOf c = ℓ-1)
    (hne : 2-(c : ZMod ℓ) ≠ 0) (hs : IsSquare (2-(c : ZMod ℓ))) :
    ∃ d : ℕ, 0 < d ∧ Even d ∧ (c : ZMod ℓ)^d = (2-(c : ZMod ℓ))⁻¹ := by
  obtain ⟨z,hz⟩ := hs
  have hz0 : z ≠ 0 := fun h => hne (by simp [hz,h])
  let u := Units.mk0 z hz0
  have gen : Subgroup.zpowers c = ⊤ := (Subgroup.zpowers c).eq_top_of_card_eq (by
    rw [Nat.card_zpowers,hc,Nat.card_units,Nat.card_eq_fintype_card,ZMod.card])
  obtain ⟨j,hj⟩ := (Submonoid.mem_powers_iff u⁻¹ c).mp
    (mem_powers_iff_mem_zpowers.mpr (gen ▸ Subgroup.mem_top _))
  have root : (c : ZMod ℓ)^(j+orderOf c) = z⁻¹ := by
    rw [← Units.val_pow_eq_pow_val,pow_add,pow_orderOf_eq_one,mul_one,hj]
    rfl
  refine ⟨(j+orderOf c)*2, by rw [hc]; omega, ⟨j+orderOf c, by omega⟩,?_⟩
  rw [pow_mul,root,hz,pow_two,mul_inv_rev]

private theorem parameters {t d : ℕ} (c : ZMod ℓ) (h1 : c ≠ 1) (h2 : 2-c ≠ 0)
    (ht : (t : ZMod ℓ) = c) (hd : c^d = (2-c)⁻¹) :
    (pointsOfRank t d : ZMod ℓ) = (2-c)⁻¹ ∧
    (pointsOfRank t (d+1) : ZMod ℓ) = 2*(2-c)⁻¹ := by
  have hs : (pointsOfRank t d : ZMod ℓ) = ∑ i ∈ Finset.range d, c^i := by simp [pointsOfRank,ht]
  have hk : (pointsOfRank t d : ZMod ℓ) = (2-c)⁻¹ := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h1 : c-1 ≠ 0)
    rw [hs,geom_sum_mul,hd]
    field_simp
    ring
  refine ⟨hk,?_⟩
  rw [show pointsOfRank t (d+1) = pointsOfRank t d + t^d by simp [pointsOfRank,Finset.sum_range_succ],
    Nat.cast_add,Nat.cast_pow,hk,ht,hd]
  ring

theorem size_mod_two {t : ℕ} (ht : t % 2 = 1) (s : ℕ) :
    pointsOfRank t s ≡ s [MOD 2] := by
  induction s with
  | zero => simp [pointsOfRank,Nat.ModEq]
  | succ s ih =>
    have hp : t^s ≡ 1 [MOD 2] := by simpa using
      (Nat.ModEq.pow s (show t ≡ 1 [MOD 2] from ht))
    simpa only [pointsOfRank,Finset.sum_range_succ] using ih.add hp

/-- A primitive root with the specified square gives a genuine nonsquare
order two modulo four. The construction only requires the prime to be odd. -/
theorem nonsquare_seed (hℓ : 2 < ℓ) (c : (ZMod ℓ)ˣ) (hc : orderOf c = ℓ-1)
    (hs : IsSquare (2-(c : ZMod ℓ))) (hne : 2-(c : ZMod ℓ) ≠ 0) :
    ∃ n : ℕ, HadamardModular.HasMH ℓ n ∧ n % 4 = 2 ∧ ¬IsSquare (n : ZMod ℓ) := by
  classical
  have ns := primitive_nonsquare hℓ c hc
  have h1 : (c : ZMod ℓ) ≠ 1 := fun h => ns (h ▸ ⟨1,by simp⟩)
  obtain ⟨d,_,hev,hd⟩ := dimension hℓ c hc hne hs
  obtain ⟨t,_,ht,ht4,htc⟩ := prime_one_mod_four hℓ c c.ne_zero
  obtain ⟨q,hq2,hq,hq4,hqc⟩ := prime_one_mod_four hℓ ((2-(c : ZMod ℓ))/c)
    (div_ne_zero hne c.ne_zero)
  let : Fact t.Prime := ⟨ht⟩
  let : Fact q.Prime := ⟨hq⟩
  let v := pointsOfRank t (d+1)
  obtain ⟨hk,hv⟩ := parameters (ℓ := ℓ) (t := t) (d := d) (c : ZMod ℓ) h1 hne htc hd
  have bal : 2*(pointsOfRank t d : ZMod ℓ) = v := by rw [hk]; exact hv.symm
  have param : (q : ZMod ℓ)*((v : ZMod ℓ)-1) = 1 := by
    change (q : ZMod ℓ)*((pointsOfRank t (d+1) : ZMod ℓ)-1) = 1
    rw [hqc,hv]
    field_simp [hne,c.ne_zero]
    ring
  obtain ⟨sign,gram⟩ := paley_projective_block (F := ZMod t) (d := d) (ZMod q) (ZMod ℓ)
    (by rw [ZMod.ringChar_zmod_n]; omega) (by simpa using bal) (by simpa using param)
  let M := HadamardCharacterBlock.block (HadamardConferenceBlock.paley (ZMod q) (ZMod ℓ))
    (HadamardConferenceBlock.signed (incidence (ZMod t) d (ZMod ℓ)))
  have H : HadamardModular.IsMH M :=
    ⟨sign, fun i j h => by simpa [h] using gram i j⟩
  refine ⟨(q+1)*v, ?_, ?_, ?_⟩
  · simpa [v,point_count] using HadamardModular.hasMH_of_fintype H
  · have hp : v % 2 = 1 := by
      have := size_mod_two (show t%2=1 by omega) (d+1)
      obtain ⟨a,ha⟩ := hev
      change v % 2 = (d+1)%2 at this
      omega
    have hqsucc : (q+1)%4=2 := by omega
    rw [Nat.mul_mod,hqsucc]
    omega
  · have nval : (((q+1)*v : ℕ) : ZMod ℓ) = 4/((2-(c : ZMod ℓ))*c) := by
      push_cast
      change ((q : ZMod ℓ)+1)*(pointsOfRank t (d+1) : ZMod ℓ) = _
      rw [hv,hqc]
      field_simp [hne,c.ne_zero]
      ring
    intro hn
    apply ns
    have htwo : (2 : ZMod ℓ) ≠ 0 := by
      change ((2 : ℕ) : ZMod ℓ) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hℓ
    have hfour : (4 : ZMod ℓ) ≠ 0 := by
      rw [show (4 : ZMod ℓ) = 2*2 by ring]
      exact mul_ne_zero htwo htwo
    have sq4 : IsSquare (4 : ZMod ℓ) := ⟨2,by ring⟩
    rw [nval] at hn
    have eq : (c : ZMod ℓ) = 4/((2-(c : ZMod ℓ))*(4/((2-(c : ZMod ℓ))*c))) := by
      field_simp [hne,c.ne_zero,hfour]
    exact eq.symm ▸ sq4.div (hs.mul hn)

#print axioms nonsquare_seed

end HadamardPrimitiveProjectiveSeed
