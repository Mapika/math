import Unsolved.Papers.HadamardSeedPropagation
import Unsolved.Papers.HadamardSquareSeed

/-!
# Asymptotic modular Hadamard matrices at every odd prime

All sufficiently large multiples of four and all sufficiently large
orders square modulo the fixed prime admit sign matrices. The remaining
admissible classes reduce to finding one nonsquare seed whose order is
two modulo four. This is the residue-class assembly in Kuperberg's
Conjecture 5.1 (https://doi.org/10.1002/jcd.21522).
-/

namespace HadamardPrimeClasses
open HadamardModular

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The single seed required to cover the even nonsquare classes. -/
def HasEvenNonsquare (ℓ : ℕ) : Prop :=
  ∃ s : ℕ, s%4=2 ∧ ¬ IsSquare (s : ZMod ℓ) ∧ HasMH ℓ s

private theorem four_coprime (hℓ : 2 < ℓ) : (4:ℕ).Coprime ℓ := by
  have h := (Nat.coprime_primes Nat.prime_two (Fact.out : ℓ.Prime)).mpr (by omega)
  exact Nat.coprime_mul_iff_left.mpr ⟨h,h⟩

private theorem same_class (hℓ : 2 < ℓ) {s n : ℕ} (h4 : s%4=n%4)
    (hr : (s:ZMod ℓ)=n) : s ≡ n [MOD 4*ℓ] :=
  (Nat.modEq_and_modEq_iff_modEq_mul (four_coprime hℓ)).mp
    ⟨h4,(ZMod.natCast_eq_natCast_iff _ _ _).mp hr⟩

private theorem unit_seed (hℓ : 2 < ℓ) (j : ℕ) :
    ∃ s : ℕ, s%4=j%4 ∧ (s:ZMod ℓ)=1 ∧ HasMH ℓ s := by
  obtain ⟨N,hN⟩ := HadamardResidueOne.eventually_one
    ((Fact.out : ℓ.Prime).odd_of_ne_two (by omega))
  let z := Nat.chineseRemainder (four_coprime hℓ) j 1
  let s : ℕ := z.val + 4*ℓ*N
  have he : s ≡ z.val [MOD 4*ℓ] := by simp [Nat.ModEq,s]
  have h1 : s ≡ 1 [MOD ℓ] := (he.of_mul_left 4).trans z.property.2
  exact ⟨s,(he.of_mul_right ℓ).trans z.property.1,
      by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1,
      hN s (Nat.le_trans (Nat.le_mul_of_pos_left N (by positivity : 0<4*ℓ)) (Nat.le_add_left _ _)) h1⟩

private theorem square_class (hℓ : 2 < ℓ) (n : ℕ) (hs : IsSquare (n : ZMod ℓ)) :
    ∃ s, s ≡ n [MOD 4*ℓ] ∧ HasMH ℓ s := by
  by_cases hz : (n:ZMod ℓ)=0
  · exact ⟨n,Nat.ModEq.refl _,base_zero n hz⟩
  obtain ⟨t,_,_,ht4,htr,hT⟩ := HadamardSquareSeed.odd_square_seed
    ((Fact.out : ℓ.Prime).odd_of_ne_two (by omega)) hz hs
  obtain ⟨s,hs4,hsr,hS⟩ := unit_seed hℓ n
  refine ⟨(t*t)*s,same_class hℓ ?_ ?_,tensor hT hS⟩
  · rw [Nat.mul_mod,ht4,hs4]; omega
  · rw [Nat.cast_mul,htr,hsr,mul_one]

private theorem four_class (hℓ : 2 < ℓ) (n : ℕ) (h4 : n%4=0) :
    ∃ s, s ≡ n [MOD 4*ℓ] ∧ HasMH ℓ s := by
  by_cases h1 : (n:ZMod ℓ)=1
  · exact square_class hℓ n (by rw [h1]; exact IsSquare.one)
  obtain ⟨q,_,hq,hq4,hqr⟩ :=
    HadamardCoprimeSteps.prime_three_mod_four hℓ ((n:ZMod ℓ)-1) (sub_ne_zero.mpr h1) 0
  let : Fact q.Prime := ⟨hq⟩
  refine ⟨q+1,same_class hℓ (by omega) ?_,paley q hq4⟩
  rw [Nat.cast_add_one,hqr]; ring

private theorem nonsquare_class (hℓ : 2 < ℓ) (n : ℕ) (h4 : n%4=2)
    (hr : ¬ IsSquare (n : ZMod ℓ)) (hL : HasEvenNonsquare ℓ) :
    ∃ s, s ≡ n [MOD 4*ℓ] ∧ HasMH ℓ s := by
  obtain ⟨L,hL4,hns,H⟩ := hL
  have hu : (L:ZMod ℓ)≠0 := fun h => hns (h ▸ IsSquare.zero)
  have hv : (n:ZMod ℓ)≠0 := fun h => hr (h ▸ IsSquare.zero)
  have hs : IsSquare ((n:ZMod ℓ)/L) := by
    apply (quadraticChar_one_iff_isSquare (div_ne_zero hv hu)).mp
    have hc := congrArg (quadraticChar (ZMod ℓ)) (div_mul_cancel₀ (n:ZMod ℓ) hu)
    rw [map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr hr,
      quadraticChar_neg_one_iff_not_isSquare.mpr hns] at hc
    omega
  obtain ⟨t,_,_,ht4,htr,hT⟩ := HadamardSquareSeed.odd_square_seed
    ((Fact.out : ℓ.Prime).odd_of_ne_two (by omega)) (div_ne_zero hv hu) hs
  refine ⟨(t*t)*L,same_class hℓ ?_ ?_,tensor hT H⟩
  · rw [Nat.mul_mod,ht4,hL4,h4]
  · rw [Nat.cast_mul,htr,div_mul_cancel₀ _ hu]

/-- This portion of the general conjecture covers all odd prime moduli.
In particular, all sufficiently large multiples of four admit matrices. -/
theorem eventually_four_or_square (hℓ : 2 < ℓ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (4 ∣ n ∨ IsSquare (n:ZMod ℓ)) → HasMH ℓ n := by
  obtain ⟨N,hN⟩ := HadamardSeedPropagation.uniform_seed_threshold hℓ
  refine ⟨N,fun n hn h => hN n hn ?_⟩
  rcases h with h | h
  · exact four_class hℓ n (Nat.mod_eq_zero_of_dvd h)
  · exact square_class hℓ n h

/-- One even nonsquare seed suffices for the entire equivalence. -/
theorem classification_of_seed (hℓ : 2 < ℓ) (hL : HasEvenNonsquare ℓ) :
    ∃ N, ∀ n, N ≤ n → (HasMH ℓ n ↔ Even n ∨ IsSquare (n:ZMod ℓ)) := by
  obtain ⟨N,hN⟩ := HadamardSeedPropagation.uniform_seed_threshold hℓ
  refine ⟨N,fun n hn => ⟨fun H => ?_, fun h => hN n hn ?_⟩⟩
  · rcases Nat.even_or_odd n with he | ho
    · exact Or.inl he
    · exact Or.inr (square_of_odd H ho)
  · by_cases hs : IsSquare (n:ZMod ℓ)
    · exact square_class hℓ n hs
    obtain ⟨k,hk⟩ := h.resolve_right hs
    by_cases h4 : n%4=0
    · exact four_class hℓ n h4
    · exact nonsquare_class hℓ n (by omega) hs hL

#print axioms eventually_four_or_square
#print axioms classification_of_seed

end HadamardPrimeClasses
