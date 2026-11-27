import Unsolved.Papers.HadamardSingularSpectrum

/-!
# The eventual spectrum from two twice-odd seed classes

If 2 is a nonsquare modulo an odd prime p, the residues 4p and 8p
modulo p² represent both possible quadratic characters of the unit
cofactor. Two twice-odd seeds at the full modulus suffice.
-/
namespace HadamardTwoSeedSpectrum
open HadamardModular HadamardPrimePowerLift

/-- Multiplying a nonzero denominator by a nonsquare switches the quadratic class. -/
theorem square_ratio {p : ℕ} [Fact p.Prime] {w z : ZMod p}
    (hw : w≠0) (hn : ¬IsSquare z) {x : ZMod p} (hx : x≠0) :
    IsSquare (x/w) ∨ IsSquare (x/(w*z)) := by
  by_cases sq : IsSquare (x/w)
  · exact Or.inl sq
  right
  have hz : z≠0 := fun h => hn (h ▸ IsSquare.zero)
  rw [div_mul_eq_div_div]
  apply (quadraticChar_one_iff_isSquare (div_ne_zero (div_ne_zero hx hw) hz)).mp
  have h := congrArg (quadraticChar (ZMod p)) (div_mul_cancel₀ (x/w) hz)
  rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hn,
    quadraticChar_neg_one_iff_not_isSquare.mpr sq] at h
  omega

private theorem divide_seed {p : ℕ} (hp : p.Prime) (t a : ℕ) (ht : t≡a*p [MOD p^2]) :
    ∃ b : ℕ, t=p*b ∧ b ≡ a [MOD p] := by
  obtain ⟨b,rfl⟩ := (ht.dvd_iff (dvd_pow_self p (by decide : 2≠0))).mpr (dvd_mul_left p a)
  refine ⟨b,rfl,Nat.ModEq.mul_left_cancel' hp.ne_zero ?_⟩
  simpa only [pow_two,mul_comm a p] using ht

/-- Tensor a twice-odd seed with a matching square-order matrix. -/
private theorem odd_valuation_seed {p : ℕ} [Fact p.Prime] (ho : Odd p) {e k c n L b : ℕ} (hn : n%4=2)
    (eqn : n=p^(2*k+1)*c) (hc : ¬p∣c) (hL : L≡2 [MOD 4])
    (eqL : L=p*b) (hb : ¬p∣b) (ratio : IsSquare ((c:ZMod p)/(b:ZMod p)))
    (HL : HasMH (p^(e+1)) L) :
    ∃ t : ℕ, t ≡ n [MOD 4*p^(e+1)] ∧ HasMH (p^(e+1)) t := by
  let m := p^(e+1)
  have hm : Odd m := ho.pow
  have unit (v : ℕ) (hv : ¬p∣v) : IsUnit (v:ZMod m) :=
    (unit_iff (p:=p) e _).mpr (by simpa only [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff] using hv)
  let cu := (unit c hc).unit
  let bu := (unit b hb).unit
  have cuv : (cu:ZMod m)=c := IsUnit.unit_spec _
  have buv : (bu:ZMod m)=b := IsUnit.unit_spec _
  have redq : red (p:=p) e (↑(cu/bu):ZMod m)=(c:ZMod p)/(b:ZMod p) := by
    change red e ((cu:ZMod m)*(↑bu⁻¹:ZMod m))=_
    rw [map_mul,map_units_inv,cuv,buv,map_natCast,map_natCast,div_eq_mul_inv]
  obtain ⟨v,hv⟩ := square_lift e ho (cu/bu) (redq ▸ ratio)
  have ev := congrArg Units.val ((div_eq_iff_eq_mul).mp hv)
  change (cu:ZMod m)=(v:ZMod m)^2*(bu:ZMod m) at ev
  rw [cuv,buv] at ev
  let z := (p:ZMod m)^k*v
  have hmpos : 0<m := pow_pos (Fact.out : p.Prime).pos _
  let : NeZero m := ⟨hmpos.ne'⟩
  obtain ⟨t,ht,hr,HT⟩ := HadamardSingularSquareSeed.root_seed hm z.val
  rw [ZMod.natCast_zmod_val] at hr
  refine ⟨t*t*L,(Nat.modEq_and_modEq_iff_modEq_mul
    ((Nat.coprime_two_left.mpr hm).pow_left 2 : (4:ℕ).Coprime m)).mp ⟨?_,?_⟩,tensor HT HL⟩
  · obtain ⟨j,hj⟩ := ht
    change (t*t*L)%4=n%4
    change L%4=2 at hL
    rw [Nat.mul_mod,Nat.mul_mod t t 4,hL,hn]
    have h : t%4=1 ∨ t%4=3 := by omega
    rcases h with h|h <;> rw [h]
  · apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
    rw [eqn,eqL]; push_cast
    rw [hr,ev,pow_succ,show 2*k=k*2 by omega,pow_mul]
    dsimp [z]; ring

/-- The two order residues modulo the prime square suffice for every even order in the tail.
The seed matrices themselves are required at the full modulus. -/
theorem spectrum_of_classes {p u v : ℕ} [Fact p.Prime] (hp : p.Prime) (ho : Odd p)
    (hu : (u : ZMod p) ≠ 0) (hv : (v : ZMod p) ≠ 0)
    (cover : ∀ x : ZMod p, x ≠ 0 → IsSquare (x/(u:ZMod p)) ∨ IsSquare (x/(v:ZMod p)))
    (e : ℕ) (he : 0<e)
    (seeds : (∃ t : ℕ, t≡2 [MOD 4] ∧ t≡u*p [MOD p^2] ∧ HasMH (p^e) t) ∧
             (∃ t : ℕ, t≡2 [MOD 4] ∧ t≡v*p [MOD p^2] ∧ HasMH (p^e) t)) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH (p^e) n ↔ Even n ∨ IsSquare (n:ZMod (p^e))) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let m := p^(e+1)
  have hm : Odd m := ho.pow
  obtain ⟨⟨X,x4,xmod,HX⟩,⟨Y,y4,ymod,HY⟩⟩ := seeds
  obtain ⟨O,hO⟩ := HadamardSingularSpectrum.odd_spectrum hp ho (e+1) (by omega)
  obtain ⟨E,hE⟩ := HadamardSingularSpectrum.even_valuation hp ho (e+1) (by omega)
  obtain ⟨T,hT⟩ := HadamardOddUnitPropagation.uniform_seed_threshold hm
  obtain ⟨F,hF⟩ := HadamardPrimePowerAsymptotic.integer_matrices hp ho (e+1) (by omega)
  refine ⟨max O (max E (max T F))+1,fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ev|odd
  · suffices H : HasMH m n by exact ⟨fun _ => Or.inl ev, fun _ => H⟩
    by_cases four : 4∣n
    · obtain ⟨A,hA,g⟩ := hF n (by omega) four
      exact (hasMH_iff_integer ..).mpr ⟨A,hA,g _ (dvd_mul_left _ _)⟩
    have hn4 : n%4=2 := by obtain ⟨j,hj⟩ := ev; omega
    obtain ⟨s,c,hc,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n≠0) p hp.ne_one
    rcases Nat.even_or_odd s with ⟨k,hk⟩|⟨k,hk⟩
    · exact hE n (by omega) ev k c hc (by simpa only [hk,two_mul] using eq)
    have eqn : n=p^(2*k+1)*c := hk ▸ eq
    have zero : (n:ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (eqn ▸ (dvd_pow_self p (by omega : 2*k+1≠0)).trans (dvd_mul_right ..))
    apply hT n (by omega) ((unit_iff (p:=p) e _).mpr (by simp [map_sub,map_natCast,zero]))
    have c0 : (c:ZMod p)≠0 := fun h => hc ((ZMod.natCast_eq_zero_iff ..).mp h)
    rcases cover _ c0 with sq|sq
    · obtain ⟨b,eqb,bb⟩ := divide_seed hp X u xmod
      have bv : (b:ZMod p)=u := (ZMod.natCast_eq_natCast_iff ..).mpr bb
      have nb : ¬p∣b := fun h => hu (bv ▸ (ZMod.natCast_eq_zero_iff ..).mpr h)
      exact odd_valuation_seed ho hn4 eqn hc x4 eqb nb (bv ▸ sq) HX
    · obtain ⟨b,eqb,bb⟩ := divide_seed hp Y v ymod
      have bv : (b:ZMod p)=v := (ZMod.natCast_eq_natCast_iff ..).mpr bb
      have nb : ¬p∣b := fun h => hv (bv ▸ (ZMod.natCast_eq_zero_iff ..).mpr h)
      exact odd_valuation_seed ho hn4 eqn hc y4 eqb nb (bv ▸ sq) HY
  · simpa only [Nat.not_even_iff_odd.mpr odd,false_or] using hO n (by omega) odd

/-- Doubling supplies the second class whenever two is a nonsquare. -/
theorem spectrum {p : ℕ} (hp : p.Prime) (ho : Odd p) (hnonsq : ¬IsSquare (2:ZMod p))
    (e : ℕ) (he : 0<e)
    (seeds : (∃ t : ℕ, t≡2 [MOD 4] ∧ t≡4*p [MOD p^2] ∧ HasMH (p^e) t) ∧
             (∃ t : ℕ, t≡2 [MOD 4] ∧ t≡8*p [MOD p^2] ∧ HasMH (p^e) t)) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH (p^e) n ↔ Even n ∨ IsSquare (n:ZMod (p^e))) := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2:ZMod p)≠0 := fun h => hnonsq (h ▸ IsSquare.zero)
  have h4 : (4:ZMod p)≠0 := by simpa only [show (4:ZMod p)=2*2 by norm_num] using mul_ne_zero h2 h2
  have h8 : (8:ZMod p)≠0 := by simpa only [show (8:ZMod p)=4*2 by norm_num] using mul_ne_zero h4 h2
  exact spectrum_of_classes (u:=4) (v:=8) hp ho h4 h8 (fun _ hx => by simpa only [Nat.cast_ofNat,show (4:ZMod p)*2=8 by norm_num] using square_ratio h4 hnonsq hx) e he seeds

#print axioms spectrum_of_classes
#print axioms spectrum
end HadamardTwoSeedSpectrum
