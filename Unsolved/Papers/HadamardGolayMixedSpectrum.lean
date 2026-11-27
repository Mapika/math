import Unsolved.Papers.HadamardGolayMixedMultiplier
import Unsolved.Papers.HadamardMixedSingularSpectrum

/-!
# Eventual matrix orders from periodic Golay pairs at a mixed odd modulus

At p^a Q, with every prime of Q three modulo four, a Golay pair of length 2p
supplies a valuation-one order multiplier. A pair of half-length r coprime
to Q with 2r nonsquare modulo p supplies the other unit square class.
-/

namespace HadamardGolayMixedSpectrum
open HadamardGolayMixedMultiplier HadamardModular HadamardLocalSigns

/-- No condition on the order of two in the complementary modulus is needed. -/
theorem spectrum_of_pairs {p r Q : ℕ} [Fact p.Prime] (hp : Odd p) (hr : Odd r)
    (hQ : Odd Q) (pc : p.Coprime Q) (rc : r.Coprime Q)
    (primes : ∀ q : ℕ, q.Prime → q∣Q → q%4=3) (e : ℕ)
    (non : ¬IsSquare ((2*r:ℕ):ZMod p)) (P : HasPair p) (R : HasPair r) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH (p^(e+1)*Q) n ↔
      4∣n ∨ (Even n ∧ EvenValuations Q n) ∨ (Odd n ∧ IsSquare (n:ZMod (p^(e+1)*Q)))) := by
  let M := p^(e+1)*Q
  have hm : Odd M := hp.pow.mul hQ
  have ho := hm.add_even (by decide : Even 2)
  have hc : (M+2).Coprime Q := by simpa [M] using Nat.coprime_two_left.mpr hQ
  have nc : ((M+2:ℕ):ZMod p)=2 := by simp [M,pow_succ]
  apply HadamardMixedSingularSpectrum.spectrum_two_multipliers hp hQ pc primes
  · refine ⟨r*(M+2),hr.mul ho,?_,rc.mul_left hc,multiplier hm hr R⟩
    simpa [Nat.cast_mul,nc,mul_comm] using non
  · refine ⟨p*(M+2),2,hp.mul ho,?_,?_,pc.mul_left hc,multiplier hm hp P⟩
    · have pp := (Fact.out : p.Prime)
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h
      exact hp.not_two_dvd_nat (eq.symm ▸ dvd_refl 2)
    · simp [M]

private theorem known_pair {p : ℕ} (h : p ∈ [5,13,17,29,37,41,61,101,113]) : HasPair p := by
  by_cases old : p ∈ [13,29,37,61,101]
  · exact HadamardGolayData.known p old
  · apply HadamardGolayData.product_inputs
    simp_all

private theorem square_classes {p : ℕ} (h : p ∈ [5,13,17,29,37,41,61,101,113]) :
    ∃ r : ℕ, Odd r ∧ (r=1 ∨ r=5 ∨ r=13) ∧ ¬IsSquare ((2*r:ℕ):ZMod p) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact ⟨1,by decide,by decide,by decide +kernel⟩
                  | exact ⟨5,by decide,by decide,by decide +kernel⟩
                  | exact ⟨13,by decide,by decide,by decide +kernel⟩

/-- The nine published half-lengths work at all exponents and all allowed complements. -/
theorem spectrum {p Q : ℕ} (h : p ∈ [5,13,17,29,37,41,61,101,113]) (hQ : Odd Q)
    (primes : ∀ q : ℕ, q.Prime → q∣Q → q%4=3) (e : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH (p^(e+1)*Q) n ↔
      4∣n ∨ (Even n ∧ EvenValuations Q n) ∨ (Odd n ∧ IsSquare (n:ZMod (p^(e+1)*Q)))) := by
  have hp : p.Prime ∧ Odd p ∧ p%4=1 := by
    revert h
    exact (by decide +kernel : ∀ x ∈ [5,13,17,29,37,41,61,101,113], x.Prime ∧ Odd x ∧ x%4=1) p
  let : Fact p.Prime := ⟨hp.1⟩
  have cop (k : ℕ) (hk : k.Prime) (k4 : k%4=1) : k.Coprime Q :=
    hk.coprime_iff_not_dvd.mpr fun hd => by have := primes k hk hd; omega
  obtain ⟨r,ro,choices,non⟩ := square_classes h
  have rc : r.Coprime Q := by
    rcases choices with rfl|rfl|rfl
    · exact Nat.coprime_one_left _
    · exact cop _ (by decide : Nat.Prime 5) (by decide)
    · exact cop _ (by decide : Nat.Prime 13) (by decide)
  have pair : HasPair r := by
    rcases choices with rfl|rfl|rfl
    · exact ⟨0,1,by decide +kernel⟩
    · exact known_pair (by decide)
    · exact known_pair (by decide)
  exact spectrum_of_pairs hp.2.1 ro hQ (cop p hp.1 hp.2.2) rc primes e non (known_pair h) pair

/-- In particular the exponents of both five and three may be arbitrary. -/
theorem five_three (a b : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH (5^(a+1)*3^b) n ↔
      4∣n ∨ (Even n ∧ EvenValuations (3^b) n) ∨ (Odd n ∧ IsSquare (n:ZMod (5^(a+1)*3^b)))) := by
  apply spectrum (p:=5) (by decide) ((by decide : Odd 3).pow) _ a
  intro q hq hd
  have h := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
  simp [h]

#print axioms spectrum_of_pairs
#print axioms spectrum
#print axioms five_three
end HadamardGolayMixedSpectrum
