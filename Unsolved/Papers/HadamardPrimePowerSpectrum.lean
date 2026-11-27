import Unsolved.Papers.HadamardPrimePowerNonsquare
import Unsolved.Papers.HadamardOddCompositeSquares
import Unsolved.Papers.HadamardPrimePowerAsymptotic
import Unsolved.Papers.HadamardPrimeSquareObstruction

/-!
# The coprime spectrum at odd prime powers and the full spectrum at certain squares

At a unit nonsquare order two modulo four, the nonsquare seed supplies the
nonsquare factor and an affine-plane square table adjusts its order to the
given residue. The predecessor is a unit, so the class propagates. At a
prime square with prime three modulo four, the self-dual code obstruction
covers the remaining singular orders. Compare Kuperberg's prime conjecture
(https://arxiv.org/abs/1409.0148).
-/
namespace HadamardPrimePowerSpectrum
open HadamardModular HadamardPrimePowerLift

private theorem reduce {m r n : ℕ} (d : r∣m) (h : HasMH m n) : HasMH r n := by
  obtain ⟨H,hs,hG⟩ := (hasMH_iff_integer _ _).mp h
  exact (hasMH_iff_integer _ _).mpr ⟨H,hs,fun i j => (hG i j).of_dvd (by exact_mod_cast d)⟩

private theorem nonsquare_class {p : ℕ} [Fact p.Prime] (ho : Odd p) (e n : ℕ)
    (hn : n%4=2) (hns : ¬IsSquare (n:ZMod p)) :
    ∃ s : ℕ,s ≡ n [MOD 4*p^(e+1)] ∧ HasMH (p^(e+1)) s := by
  let m := p^(e+1)
  have hm : Odd m := ho.pow
  obtain ⟨L,h4,hL,HL⟩ := HadamardPrimePowerNonsquare.nonsquare_seed e ho
  have hn0 : (n:ZMod p)≠0 := fun h => hns (h ▸ IsSquare.zero)
  have hL0 : (L:ZMod p)≠0 := fun h => hL (h ▸ IsSquare.zero)
  let u := ((unit_iff e (n:ZMod m)).mpr (by simpa only [map_natCast] using hn0)).unit
  let v := ((unit_iff e (L:ZMod m)).mpr (by simpa only [map_natCast] using hL0)).unit
  have hu : (u:ZMod m)=n := IsUnit.unit_spec _
  have hv : (v:ZMod m)=L := IsUnit.unit_spec _
  have quot : IsSquare ((n:ZMod p)/L) := by
    apply (quadraticChar_one_iff_isSquare (div_ne_zero hn0 hL0)).mp
    have eq := congrArg (quadraticChar (ZMod p)) (div_mul_cancel₀ (n:ZMod p) hL0)
    rw [map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr hns,
      quadraticChar_neg_one_iff_not_isSquare.mpr hL] at eq
    omega
  have redq : red e (↑(u/v):ZMod m)=(n:ZMod p)/L := by
    change red e ((u:ZMod m)*(↑v⁻¹:ZMod m))=_
    rw [map_mul,map_units_inv,hu,hv,map_natCast,map_natCast,div_eq_mul_inv]
  obtain ⟨w,hw⟩ := square_lift e ho (u/v) (redq ▸ quot)
  obtain ⟨t,ht,htp,ht4,htw⟩ := HadamardOddUnitPropagation.prime_three hm w (m+2)
  let : Fact t.Prime := ⟨htp⟩
  have Ht := HadamardSquareSeed.of_odd_prime hm (by omega : m<t) (htp.odd_of_ne_two (by omega))
  refine ⟨(t*t)*L,?_,tensor Ht HL⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_two_left.mpr hm).pow_left 2 : (4:ℕ).Coprime m)).mp
  · constructor
    · change (t*t*L)%4=n%4
      rw [Nat.mul_mod, Nat.mul_mod t t 4, ht4,h4,hn]
    · apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
      have eq := (div_eq_iff_eq_mul).mp hw
      have tval : (t:ZMod m)*(t:ZMod m)*L=n := by
        rw [htw,← hv,← hu]
        simpa only [Units.val_mul,Units.val_pow_eq_pow_val,pow_two] using congrArg Units.val eq.symm
      simpa only [Nat.cast_mul] using tval

/-- At all coprime orders, one threshold covers both parities. -/
theorem coprime_spectrum {p : ℕ} (hp : p.Prime) (ho : Odd p) (e : ℕ) (he : 0<e) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → ¬p∣n →
      (HasMH (p^e) n ↔ Even n ∨ IsSquare (n:ZMod p)) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let : Fact p.Prime := ⟨hp⟩
  let m := p^(e+1)
  have hm : Odd m := ho.pow
  obtain ⟨S,hS⟩ := HadamardOddCompositeSquares.eventually_unit_squares hm
  obtain ⟨T,hT⟩ := HadamardOddUnitPropagation.uniform_seed_threshold hm
  obtain ⟨F,hF⟩ := HadamardPrimePowerAsymptotic.eventually_four_prime_power hp ho (e+1) (by omega)
  refine ⟨max F (max S T),fun n hn hcop => ⟨?_,?_⟩⟩
  · intro H
    rcases Nat.even_or_odd n with h|h
    · exact Or.inl h
    · exact Or.inr (square_of_odd (reduce (dvd_pow_self p (Nat.succ_ne_zero e)) H) h)
  · intro good
    have hn0 : (n:ZMod p)≠0 := fun h => hcop ((ZMod.natCast_eq_zero_iff ..).mp h)
    have hu := (unit_iff e (n:ZMod m)).mpr (by simpa only [map_natCast] using hn0)
    by_cases sq : IsSquare (n:ZMod p)
    · obtain ⟨v,hv⟩ := square_lift e ho hu.unit (by simpa only [hu.unit_spec,map_natCast] using sq)
      have eq := congrArg Units.val hv
      change (hu.unit:ZMod m)=(v:ZMod m)^2 at eq
      exact hS n (by omega) hu ⟨v,by simpa only [hu.unit_spec,pow_two] using eq⟩
    obtain ⟨j,hj⟩ := good.resolve_right sq
    by_cases h4 : 4∣n
    · exact reduce (dvd_mul_left _ _) (hF n (by omega) h4)
    have un : IsUnit ((n:ZMod m)-1) := (unit_iff e _).mpr (by
      rw [map_sub,map_natCast,map_one,sub_ne_zero]
      exact fun h => sq (h ▸ IsSquare.one))
    exact hT n (by omega) un (nonsquare_class ho e n (by omega) sq)

/-- A prime dividing an odd order exactly once rules out modulus p². -/
private theorem singular_even {p n : ℕ} [Fact p.Prime] (hn : p∣n) (h2 : ¬p^2∣n)
    (H : HasMH (p^2) n) : Even n := by
  obtain ⟨A,_,hA⟩ := (hasMH_iff_integer _ _).mp H
  obtain ⟨c,he⟩ := hn
  have hc : ¬p∣c := by rintro ⟨z,hz⟩; exact h2 ⟨z,by rw [he,hz,pow_two,Nat.mul_assoc]⟩
  have g (i j) : (A*A.transpose) i j ≡ (if i=j then (p:ℤ)*c else 0) [ZMOD (p:ℤ)^2] := by
    simpa only [Nat.cast_pow,← Nat.cast_mul,← he] using hA i j
  have er := HadamardPrimeSquareObstruction.twice_rank hc A g
  exact ⟨(A.map (Int.castRingHom (ZMod p))).rank,by omega⟩

/-- At odd orders and every odd prime square, zero and the invertible
squares are exactly the eventually admissible classes. -/
theorem odd_prime_square {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → Odd n →
      (HasMH (p^2) n ↔ p^2∣n ∨ (¬p∣n ∧ IsSquare (n:ZMod p))) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨B,hB⟩ := coprime_spectrum hp ho 2 (by decide)
  refine ⟨B,fun n hn hodd => ?_⟩
  by_cases h2 : p^2∣n
  · simp [h2,base_zero n ((ZMod.natCast_eq_zero_iff ..).mpr h2)]
  by_cases h1 : p∣n
  · simp [h2,h1,show ¬HasMH (p^2) n from fun H => (Nat.not_even_iff_odd.mpr hodd) (singular_even h1 h2 H)]
  simpa [h2,h1,(Nat.not_even_iff_odd.mpr hodd)] using hB n hn h1

/-- The complete large-order classification includes the singular orders. -/
theorem spectrum {p : ℕ} (hp : p.Prime) (hp4 : p%4=3) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH (p^2) n ↔
      p^2∣n ∨ 4∣n ∨ (¬p∣n ∧ (Even n ∨ IsSquare (n:ZMod p)))) := by
  let : Fact p.Prime := ⟨hp⟩
  have ho : Odd p := ⟨p/2,by omega⟩
  obtain ⟨B,hB⟩ := coprime_spectrum hp ho 2 (by decide)
  obtain ⟨F,hF⟩ := HadamardPrimePowerAsymptotic.eventually_four_prime_power hp ho 2 (by decide)
  refine ⟨max F B,fun n hn => ?_⟩
  by_cases h2 : p^2∣n
  · simp [h2,base_zero n ((ZMod.natCast_eq_zero_iff ..).mpr h2)]
  by_cases h4 : 4∣n
  · simp [h4,reduce (dvd_mul_left _ _) (hF n (by omega) h4)]
  by_cases h1 : p∣n
  · simp [h2,h4,h1,show ¬HasMH (p^2) n from fun H =>
      h4 (HadamardPrimeSquareObstruction.four_dvd_order hp4 dvd_rfl h1 h2 H)]
  simpa [h2,h4,h1] using hB n (by omega) h1

#print axioms coprime_spectrum
#print axioms odd_prime_square
#print axioms spectrum
end HadamardPrimePowerSpectrum
