import Unsolved.Papers.HadamardSingularSpectrum
import Unsolved.Papers.HadamardOddValuation

/-!
STATUS: PARTIAL

# The complete eventual spectrum at powers of primes congruent to three modulo four

At an even order of odd p-adic valuation below the modulus exponent,
Wilson’s Theorem 5.4 and the Witt criterion in his Theorem 5.2 give a
self-dual middle code and force divisibility by four
(https://www.math.uniri.hr/NATO-ASI/abstracts/wilson.pdf). At an odd order
the exact criterion is that the order represent a square modulo the
entire prime power. The zero class occurs at every order.
-/

namespace HadamardPrimePowerFull
open HadamardModular

/-- An arithmetic criterion including singular orders of every valuation. -/
theorem spectrum {p : ℕ} (hp : p.Prime) (hp4 : p%4=3) (e : ℕ) (he : 0<e) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH (p^e) n ↔
      4∣n ∨ p^e∣n ∨ (Even n ∧ Even (n.factorization p)) ∨ (Odd n ∧ IsSquare (n:ZMod (p^e)))) := by
  let : Fact p.Prime := ⟨hp⟩
  have ho : Odd p := ⟨p/2,by omega⟩
  obtain ⟨O,hO⟩ := HadamardSingularSpectrum.odd_spectrum hp ho e he
  obtain ⟨E,hE⟩ := HadamardSingularSpectrum.even_valuation hp ho e he
  obtain ⟨F,hF⟩ := HadamardPrimePowerAsymptotic.integer_matrices hp ho e he
  refine ⟨max O (max E F)+1,fun n hn => ?_⟩
  have h4mat (h4 : 4∣n) : HasMH (p^e) n := by
    obtain ⟨A,hbin,hg⟩ := hF n (by omega) h4
    exact (hasMH_iff_integer ..).mpr ⟨A,hbin,hg _ (dvd_mul_left _ _)⟩
  by_cases full : p^e∣n
  · simp [full,base_zero n ((ZMod.natCast_eq_zero_iff ..).mpr full)]
  by_cases four : 4∣n
  · simp [four,h4mat four]
  rcases Nat.even_or_odd n with ev|odd
  · obtain ⟨s,c,hc,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n≠0) p hp.ne_one
    have cpos : c≠0 := by rintro rfl; simp at eq; omega
    have fac : n.factorization p = s := by
      rw [eq,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) cpos,Finsupp.add_apply,
        Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd hc,add_zero]
    simp only [four,full,false_or,ev,true_and,Nat.not_odd_iff_even.mpr ev,false_and,or_false,fac]
    constructor
    · intro H
      rcases Nat.even_or_odd s with h|⟨a,ha⟩
      · exact h
      exfalso
      have lt : s<e := by
        by_contra! le
        exact full (eq ▸ (pow_dvd_pow p le).trans (dvd_mul_right _ _))
      have heq : n=p^(2*a+1)*c := ha ▸ eq
      have div := heq ▸ dvd_mul_right (p^(2*a+1)) c
      have nd : ¬p^(2*a+2)∣n := by
        intro d
        exact (by omega : ¬2*a+2≤s) (fac ▸ (hp.pow_dvd_iff_le_factorization (by omega : n≠0)).mp d)
      exact four (HadamardOddValuation.four_dvd_order hp4 (pow_dvd_pow _ (by omega)) div nd H)
    · rintro ⟨a,ha⟩
      exact hE n (by omega) ev a c hc (by simpa only [ha,two_mul] using eq)
  · simpa only [four,full,false_or,Nat.not_even_iff_odd.mpr odd,false_and,odd,true_and]
      using hO n (by omega) odd

#print axioms spectrum
end HadamardPrimePowerFull
