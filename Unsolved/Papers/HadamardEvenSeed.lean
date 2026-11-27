import Unsolved.Papers.HadamardProjectiveDesign
import Unsolved.Papers.HadamardModularSeeds
import Unsolved.Papers.HadamardCoprimeSteps
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Even orders of nonsquare residue

The real matrix of order two works at primes three or five modulo eight.
At primes seven modulo eight, the signed complement of point-line incidence
in a projective plane extends a Paley seed to the residue minus four.
-/

namespace HadamardEvenSeed

open scoped BigOperators
open HadamardModular HadamardProjectiveDesign

/-- The ordinary order-two sign matrix works at every modulus. -/
theorem order_two (m : ℕ) : HasMH m 2 := by
  let H : Matrix (Fin 2) (Fin 2) (ZMod m) := !![1,1;1,-1]
  refine ⟨H, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [H]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [H,Fin.sum_univ_two]

private theorem prime_one_neg_one {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ%8 = 7) :
    ∃ t : ℕ, t.Prime ∧ t%4 = 1 ∧ (t : ZMod ℓ) = -1 := by
  have hp := Fact.out (p := ℓ.Prime)
  have h2 : 2 < ℓ := by omega
  have hc₂ := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega : 2 ≠ ℓ)
  have h₄ : (4:ℕ).Coprime ℓ := hc₂.pow_left 2
  let z := Nat.chineseRemainder h₄ 1 (ℓ-1)
  have hpred : ℓ-1+1 = ℓ := by omega
  have hu₄ : (z:ℕ).Coprime 4 := z.property.1.gcd_eq.trans (by decide)
  have huℓ : (z:ℕ).Coprime ℓ := by
    apply z.property.2.gcd_eq.trans
    nth_rw 2 [← hpred]
    exact Nat.coprime_self_add_right.mpr (by simp)
  obtain ⟨t, _, ht, hz⟩ := Nat.forall_exists_prime_gt_and_modEq ℓ
    (by positivity : 4*ℓ ≠ 0) (hu₄.mul_right huℓ)
  have hr := (ZMod.natCast_eq_natCast_iff _ _ ℓ).mpr ((hz.of_mul_left 4).trans z.property.2)
  refine ⟨t, ht, (hz.of_mul_right ℓ).trans z.property.1, ?_⟩
  rw [hr, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- The projective plane over a prime field with size one modulo four and
minus one modulo the target prime extends the initial Paley matrix. -/
theorem plane_extension {ℓ t q : ℕ} [Fact t.Prime] [Fact q.Prime]
    (ht : (t:ZMod ℓ) = -1) (hq : (q:ZMod ℓ) = -5) (hq4 : q%4=3) :
    HasMH ℓ (q + (1+t+t^2)) := by
  classical
  let F := ZMod t
  let D := incidence F 2 (ZMod ℓ)
  let S := HadamardConferenceBlock.signed D
  have hcard : Fintype.card (Points F 2) = 1+t+t^2 := by
    simp [F,point_count,pointsOfRank,Finset.sum_range_succ]
  have hv : (Fintype.card (Points F 2) : ZMod ℓ) = 1 := by
    rw [hcard]
    push_cast
    rw [ht]
    ring
  obtain ⟨hbin,hrow,_,hpair⟩ := incidence_counts (F:=F) (d:=2) (ZMod ℓ)
  have row (i : Points F 2) : ∑ j, D i j = 0 := by
    simpa [D, F, pointsOfRank, Finset.sum_range_succ, ht] using hrow i
  have pair (i j : Points F 2) (hne : i ≠ j) : ∑ u, D i u * D j u = 1 := by
    simpa [D, F, pointsOfRank, Finset.sum_range_succ] using hpair i j hne
  rw [← hcard]
  apply extend_sign (paley q hq4) S _ _ _ hv
  · intro i j
    rcases hbin i j with h | h
    · left; simp [S,HadamardConferenceBlock.signed,D,h]
    · right; simp [S,HadamardConferenceBlock.signed,D,h]; ring
  · intro i
    simp [S,HadamardConferenceBlock.signed,Finset.sum_sub_distrib,← Finset.mul_sum,row,hv]
  · intro i j hij
    have term u : S i u * S j u = 4*(D i u*D j u) - 2*D i u - 2*D j u + 1 := by
      dsimp [S,HadamardConferenceBlock.signed]; ring
    simp only [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      pair i j hij,row,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,hv,hq]
    ring

/-- A seed of order two modulo four and residue minus four when the modulus
is seven modulo eight. -/
theorem seed_seven {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ%8=7) :
    ∃ n : ℕ, n%4=2 ∧ (n:ZMod ℓ) = -4 ∧ HasMH ℓ n := by
  have hlarge : 5 < ℓ := by omega
  have hnonzero : (-5 : ZMod ℓ) ≠ 0 := by
    apply neg_ne_zero.mpr
    change ((5:ℕ) : ZMod ℓ) ≠ 0
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) hlarge ((ZMod.natCast_eq_zero_iff _ _).mp h)
  obtain ⟨t, htp, ht4, ht⟩ := prime_one_neg_one hℓ
  obtain ⟨q, _, hqp, hq4, hq⟩ := HadamardCoprimeSteps.prime_three_mod_four
    (by omega : 2 < ℓ) (-5) hnonzero ℓ
  have : Fact t.Prime := ⟨htp⟩
  have : Fact q.Prime := ⟨hqp⟩
  refine ⟨_, ?_, ?_, plane_extension ht hq hq4⟩
  · have hs : t^2%4=1 := by rw [Nat.pow_mod,ht4]
    omega
  · push_cast
    rw [ht, hq]
    ring

/-- A nonsquare seed of order two modulo four in all three nontrivial
odd prime classes modulo eight. -/
theorem nonsquare_seed {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ%8=3 ∨ ℓ%8=5 ∨ ℓ%8=7) :
    ∃ n : ℕ, n%4=2 ∧ ¬ IsSquare (n:ZMod ℓ) ∧ HasMH ℓ n := by
  rcases hℓ with h | h | h
  · exact ⟨2, rfl, fun hs => by have := (ZMod.exists_sq_eq_two_iff (by omega : ℓ ≠ 2)).mp hs; omega,
      order_two ℓ⟩
  · exact ⟨2, rfl, fun hs => by have := (ZMod.exists_sq_eq_two_iff (by omega : ℓ ≠ 2)).mp hs; omega,
      order_two ℓ⟩
  · obtain ⟨n,h4,hr,hm⟩ := seed_seven h
    refine ⟨n,h4,?_,hm⟩
    rw [hr]
    intro hs
    have hn : (2:ZMod ℓ) ≠ 0 :=
      fun e => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < ℓ)
        ((ZMod.natCast_eq_zero_iff _ _).mp e)
    obtain ⟨a,ha⟩ := hs
    have hneg : IsSquare (-1 : ZMod ℓ) := by
      refine ⟨a / 2, ?_⟩
      field_simp
      linear_combination ha
    have := ZMod.exists_sq_eq_neg_one_iff.mp hneg
    omega

#print axioms seed_seven
#print axioms nonsquare_seed

end HadamardEvenSeed
