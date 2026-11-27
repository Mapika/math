import Unsolved.Papers.HadamardJointGolay
import Mathlib.Data.List.Sublists

/-!
# A finite character test for composite modular Hadamard spectra

Euler's criterion computes the local unit characters of products of available
multipliers. Exhausting their binary vectors decides whether every unit class
is reached, uniformly in the prime-power exponents. Published periodic Golay
pairs supply both singular scalars and unit multipliers. See `docs/prime-powers.md`.
-/

namespace HadamardJointCharacters
open HadamardModular HadamardLocalSigns HadamardJointGolay
open HadamardGolayMixedMultiplier HadamardPrimePowerLift

/-- The positive character on units is encoded by true. -/
def squareBit (p n : ℕ) : Bool := decide (((n%p)^(p/2))%p=1%p)

private theorem bit_spec {p n : ℕ} [Fact p.Prime] (hn : ¬p∣n) :
    squareBit p n = true ↔ IsSquare (n:ZMod p) := by
  have nz : (n:ZMod p)≠0 := fun h => hn ((ZMod.natCast_eq_zero_iff ..).mp h)
  rw [ZMod.euler_criterion p nz]
  simp only [squareBit,decide_eq_true_eq]
  rw [← Nat.pow_mod]
  change n^(p/2) ≡ 1 [MOD p] ↔ _
  simpa only [Nat.cast_pow,Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff (n^(p/2)) 1 p).symm

private theorem ratio {p d v : ℕ} [Fact p.Prime] (hd : ¬p∣d) (hv : ¬p∣v)
    (eq : squareBit p d=squareBit p v) : IsSquare ((d:ZMod p)/(v:ZMod p)) := by
  let F := ZMod p
  have d0 : (d:F)≠0 := fun h => hd ((ZMod.natCast_eq_zero_iff ..).mp h)
  have v0 : (v:F)≠0 := fun h => hv ((ZMod.natCast_eq_zero_iff ..).mp h)
  have same : IsSquare (d:ZMod p) ↔ IsSquare (v:ZMod p) := by
    rw [← bit_spec hd,← bit_spec hv,eq]
  have ch : quadraticChar F d=quadraticChar F v := by
    by_cases h : IsSquare (d:F)
    · rw [(quadraticChar_one_iff_isSquare d0).mpr h,
        (quadraticChar_one_iff_isSquare v0).mpr (same.mp h)]
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr h,
        quadraticChar_neg_one_iff_not_isSquare.mpr (fun w => h (same.mpr w))]
  apply (quadraticChar_one_iff_isSquare (div_ne_zero d0 v0)).mp
  have eqmul := congrArg (quadraticChar F) (div_mul_cancel₀ (d:F) v0)
  rw [map_mul,ch] at eqmul
  have nz : quadraticChar F v≠0 := fun h => v0 (quadraticChar_eq_zero_iff.mp h)
  exact mul_right_cancel₀ nz (eqmul.trans (one_mul _).symm)

private theorem lift_ratio {p e d v : ℕ} [Fact p.Prime] (hp : Odd p)
    (hd : ¬p∣d) (hv : ¬p∣v) (eq : squareBit p d=squareBit p v) :
    ∃ x : ZMod (p^(e+1)), (d:ZMod (p^(e+1)))=v*x^2 := by
  let P := p^(e+1)
  have unit (k : ℕ) (hk : ¬p∣k) : IsUnit (k:ZMod P) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by omega : 0<e+1)).mpr hk
  let du := (unit d hd).unit
  let vu := (unit v hv).unit
  have dv : (du:ZMod P)=d := IsUnit.unit_spec _
  have vv : (vu:ZMod P)=v := IsUnit.unit_spec _
  have rd : red (p:=p) e (↑(du/vu):ZMod P)=(d:ZMod p)/(v:ZMod p) := by
    change red e ((du:ZMod P)*(↑vu⁻¹:ZMod P))=_
    rw [map_mul,map_units_inv,dv,vv,map_natCast,map_natCast,div_eq_mul_inv]
  obtain ⟨x,hx⟩ := square_lift e hp (du/vu) (rd ▸ ratio hd hv eq)
  have h := congrArg Units.val ((div_eq_iff_eq_mul).mp hx)
  change (du:ZMod P)=(x:ZMod P)^2*(vu:ZMod P) at h
  exact ⟨x,by simpa only [dv,vv,mul_comm] using h⟩

private theorem lift_all {K d v : ℕ} (hk : Odd K) (dc : d.Coprime K)
    (vc : v.Coprime K) (eq : ∀ p : ℕ, p.Prime → p∣K → squareBit p d=squareBit p v) :
    ∃ x : ZMod K, (d:ZMod K)=v*x^2 := by
  induction K using Nat.recOnPrimeCoprime with
  | zero => simp at hk
  | prime_pow p e pp =>
    cases e with
    | zero => rw [pow_zero]; exact ⟨0,Subsingleton.elim ..⟩
    | succ e =>
      let : Fact p.Prime := ⟨pp⟩
      have div := dvd_pow_self p (Nat.succ_ne_zero e)
      apply lift_ratio ((Nat.odd_pow_iff (Nat.succ_ne_zero e)).mp hk)
        (pp.coprime_iff_not_dvd.mp (dc.of_dvd_right div).symm)
        (pp.coprime_iff_not_dvd.mp (vc.of_dvd_right div).symm) (eq p pp div)
  | coprime a b _ _ cop ia ib =>
    have da := dvd_mul_right a b
    have db := dvd_mul_left b a
    obtain ⟨x,hx⟩ := ia (Nat.odd_mul.mp hk).1 (dc.of_dvd_right da) (vc.of_dvd_right da)
      (fun p hp h => eq p hp (h.trans da))
    obtain ⟨y,hy⟩ := ib (Nat.odd_mul.mp hk).2 (dc.of_dvd_right db) (vc.of_dvd_right db)
      (fun p hp h => eq p hp (h.trans db))
    let f := ZMod.chineseRemainder cop
    refine ⟨f.symm (x,y),f.injective ?_⟩
    rw [map_natCast,map_mul,map_natCast,map_pow,f.apply_symm_apply]
    exact Prod.ext hx hy

private def bitWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (bitWords n).map (false :: ·) ++ (bitWords n).map (true :: ·)

private theorem mem_words (xs : List Bool) : xs ∈ bitWords xs.length := by
  induction xs with
  | nil => simp [bitWords]
  | cons x xs ih => cases x <;> simp [bitWords,ih]

/-- Test whether products of the optional columns rs give all sign words on ps. -/
def spans (ps rs : List ℕ) : Bool :=
  let rows := rs.sublists.map fun l => ps.map fun p => squareBit p l.prod
  (bitWords ps.length).all (fun word => rows.contains word)

private theorem factors {K Q : ℕ} (rs : List ℕ)
    (valid : ∀ r ∈ rs, r.Coprime K ∧ Covered K Q r) :
    rs.prod.Coprime K ∧ Covered K Q rs.prod := by
  induction rs with
  | nil => exact ⟨Nat.coprime_one_left _,one _ _⟩
  | cons r rs ih =>
    obtain ⟨rc,ra⟩ := valid r (by simp)
    obtain ⟨sc,sa⟩ := ih (fun u h => valid u (by simp [h]))
    exact ⟨rc.mul_left sc,HadamardJointGolay.mul ra sa⟩

/-- The test depends on the set of primes dividing K and on the unit columns,
independently of the exponents and of the complementary modulus. -/
theorem units_of_span {K Q : ℕ} (hk : Odd K) (ps rs : List ℕ)
    (support : ∀ p : ℕ, p.Prime → p∣K → p∈ps)
    (columns : ∀ r ∈ rs, r.Coprime K ∧ Covered K Q r)
    (full : spans ps rs=true) (d : ℕ) (dc : d.Coprime K) : Covered K Q d := by
  let word := ps.map fun p => squareBit p d
  have hw : word ∈ bitWords ps.length := by simpa [word] using mem_words word
  obtain ⟨l,hl,hlw⟩ := List.mem_map.mp (List.contains_iff_mem.mp ((List.all_eq_true.mp full) _ hw))
  obtain ⟨lc,la⟩ := factors l (fun r hr => columns r ((List.mem_sublists.mp hl).subset hr))
  obtain ⟨x,hx⟩ := lift_all hk dc lc (fun p hp div =>
    (List.map_inj_left.mp hlw p (support p hp div)).symm)
  exact times_square la x hx

#print axioms units_of_span
end HadamardJointCharacters
