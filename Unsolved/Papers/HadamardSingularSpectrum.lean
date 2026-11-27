import Unsolved.Papers.HadamardPrimePowerSpectrum
import Unsolved.Papers.HadamardSingularSquareSeed
import Unsolved.Papers.HadamardSingularDet

/-!
# All odd orders at an odd prime power

The determinant detects exactly the eventual square classes, including
partly divisible orders. At a singular order the predecessor is a unit,
so a product-net square seed propagates. The same argument with an extra
nonsquare even factor covers every even order of even p-adic valuation.
-/
namespace HadamardSingularSpectrum
open HadamardModular HadamardPrimePowerLift

theorem odd_spectrum {p : ℕ} (hp : p.Prime) (ho : Odd p) (e : ℕ) (he : 0<e) :
    ∃ B : ℕ, ∀ n : ℕ,B≤n → Odd n → (HasMH (p^e) n ↔ IsSquare (n:ZMod (p^e))) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let m := p^(e+1)
  have hm : Odd m := ho.pow
  obtain ⟨S,hS⟩ := HadamardOddCompositeSquares.eventually_unit_squares hm
  obtain ⟨T,hT⟩ := HadamardSingularSquareSeed.eventually_square_predecessor hm
  refine ⟨max S T,fun n hn hodd => ⟨HadamardSingularDet.square_of_odd _ ho hodd,fun sq => ?_⟩⟩
  by_cases hu : IsUnit (n:ZMod m)
  · exact hS n (by omega) hu sq
  have zero : (n:ZMod p)=0 := by
    by_contra hz
    exact hu ((unit_iff e (n:ZMod m)).mpr (by simpa only [map_natCast] using hz))
  exact hT n (by omega) ((unit_iff e _).mpr (by simp [map_sub, map_natCast, zero])) sq

private theorem even_seed {p : ℕ} [Fact p.Prime] (ho : Odd p) (e n s c : ℕ)
    (hn : n%4=2) (hc : ¬p∣c) (eq : n=p^(2*s)*c) :
    ∃ t : ℕ,t ≡ n [MOD 4*p^(e+1)] ∧ HasMH (p^(e+1)) t := by
  let m := p^(e+1)
  have hm : Odd m := ho.pow
  have hc0 : (c:ZMod p)≠0 := fun h => hc ((ZMod.natCast_eq_zero_iff ..).mp h)
  let u := ((unit_iff e (c:ZMod m)).mpr (by simpa only [map_natCast] using hc0)).unit
  have hu : (u:ZMod m)=c := IsUnit.unit_spec _
  have prod : (n:ZMod m)=((p:ZMod m)^s)^2*(c:ZMod m) := by
    rw [eq]; push_cast; rw [mul_comm 2 s,pow_mul]
  by_cases sq : IsSquare (c:ZMod p)
  · obtain ⟨v,hv⟩ := square_lift e ho u (by simpa only [hu,map_natCast] using sq)
    have ev : (c:ZMod m)=(v:ZMod m)^2 := hu ▸ (show (u:ZMod m)=(v:ZMod m)^2 from congrArg Units.val hv)
    refine HadamardSingularSquareSeed.seed hm ⟨(p:ZMod m)^s*v,?_⟩
    rw [prod,ev]; ring
  obtain ⟨L,h4,hL,HL⟩ := HadamardPrimePowerNonsquare.nonsquare_seed e ho
  have hL0 : (L:ZMod p)≠0 := fun h => hL (h ▸ IsSquare.zero)
  let b := ((unit_iff e (L:ZMod m)).mpr (by simpa only [map_natCast] using hL0)).unit
  have hb : (b:ZMod m)=L := IsUnit.unit_spec _
  have qr : IsSquare ((c:ZMod p)/L) := by
    apply (quadraticChar_one_iff_isSquare (div_ne_zero hc0 hL0)).mp
    have h := congrArg (quadraticChar (ZMod p)) (div_mul_cancel₀ (c:ZMod p) hL0)
    rw [map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr sq,
      quadraticChar_neg_one_iff_not_isSquare.mpr hL] at h
    omega
  have redq : red e (↑(u/b):ZMod m)=(c:ZMod p)/L := by
    change red e ((u:ZMod m)*(↑b⁻¹:ZMod m))=_
    rw [map_mul,map_units_inv,hu,hb,map_natCast,map_natCast,div_eq_mul_inv]
  obtain ⟨v,hv⟩ := square_lift e ho (u/b) (redq ▸ qr)
  have ev := congrArg Units.val ((div_eq_iff_eq_mul).mp hv)
  change (u:ZMod m)=(v:ZMod m)^2*(b:ZMod m) at ev
  rw [hu,hb] at ev
  let z := (p:ZMod m)^s*v
  have hpos : 0<m := by obtain ⟨j,h⟩ := hm; omega
  let : NeZero m := ⟨hpos.ne'⟩
  obtain ⟨t,ht,hr,HT⟩ := HadamardSingularSquareSeed.root_seed hm z.val
  rw [ZMod.natCast_zmod_val] at hr
  refine ⟨t*t*L,(Nat.modEq_and_modEq_iff_modEq_mul
    ((Nat.coprime_two_left.mpr hm).pow_left 2 : (4:ℕ).Coprime m)).mp ⟨?_,?_⟩,tensor HT HL⟩
  · obtain ⟨j,hj⟩ := ht
    change (t*t*L)%4=n%4
    rw [Nat.mul_mod,Nat.mul_mod t t 4,h4,hn]
    have h : t%4=1 ∨ t%4=3 := by omega
    rcases h with h|h <;> rw [h]
  · apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
    push_cast; rw [hr,prod,ev]; unfold z; ring

/-- For an arbitrary odd prime, an even valuation of the order at that
prime suffices at all sufficiently large even orders. -/
theorem even_valuation {p : ℕ} (hp : p.Prime) (ho : Odd p) (e : ℕ) (he : 0<e) :
    ∃ B : ℕ, ∀ n : ℕ,B≤n → Even n → ∀ s c : ℕ, ¬p∣c → n=p^(2*s)*c → HasMH (p^e) n := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let m := p^(e+1)
  have hm : Odd m := ho.pow
  obtain ⟨C,hC⟩ := HadamardPrimePowerSpectrum.coprime_spectrum hp ho (e+1) (by omega)
  obtain ⟨T,hT⟩ := HadamardOddUnitPropagation.uniform_seed_threshold hm
  obtain ⟨F,hF⟩ := HadamardPrimePowerAsymptotic.integer_matrices hp ho (e+1) (by omega)
  refine ⟨max C (max T F),fun n hn ev s c hc heq => ?_⟩
  by_cases hd : p∣n
  · by_cases h4 : 4∣n
    · obtain ⟨H,hs,hg⟩ := hF n (by omega) h4
      exact (hasMH_iff_integer _ _).mpr ⟨H,hs,hg _ (dvd_mul_left _ _)⟩
    have zero := (ZMod.natCast_eq_zero_iff n p).mpr hd
    have un : IsUnit ((n:ZMod m)-1) := (unit_iff e _).mpr (by simp [zero])
    exact hT n (by omega) un (even_seed ho e n s c (by obtain ⟨j,h⟩ := ev; omega) hc heq)
  · exact (hC n (by omega) hd).mpr (Or.inl ev)

#print axioms odd_spectrum
#print axioms even_valuation
end HadamardSingularSpectrum
