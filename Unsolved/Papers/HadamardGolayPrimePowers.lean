import Unsolved.Papers.HadamardGolayInflation
import Unsolved.Papers.HadamardGolayData
import Unsolved.Papers.HadamardTwoSeedSpectrum

/-!
# Prime-power orders from an ordinary periodic Golay pair

The cyclic group of order 2p splits into its two coprime factors.
Inflating the factor of order two and then doubling the pair gives
valuation-one orders with unit cofactors represented by four and eight.
Published periodic pairs are the input to the construction.
-/

namespace HadamardGolayPrimePowers
open HadamardGoethalsSeidel HadamardMaskCheck HadamardModular
open scoped BigOperators

/-- A cyclic integer certificate gives a modular pair on the two-layer group. -/
theorem cyclic_pair {p m a b : ℕ} [NeZero p] (ho : Odd p)
    (zeroCorr : ∀ s : Fin (2*p), s.val ≠ 0 → autocorr (2*p) a s + autocorr (2*p) b s = 0) :
    ∃ f g : Fin p × Fin 2 → ZMod m, IsSign f ∧ IsSign g ∧
      ∀ s, s ≠ 0 → corr f f s + corr g g s = 0 := by
  let E : (Fin p × Fin 2) ≃+* Fin (2*p) :=
    ((ZMod.finEquiv p).prodCongr (ZMod.finEquiv 2)).trans
      (ZMod.chineseRemainder (Nat.coprime_two_right.mpr ho)).symm |>.trans
      (ZMod.ringEquivCongr (Nat.mul_comm p 2)) |>.trans (ZMod.finEquiv (2*p)).symm
  let word (w : ℕ) := fun t : Fin p × Fin 2 => maskWord (m:=m) w (E t)
  have signs (w : ℕ) : IsSign (word w) := fun t => by
    cases h : w.testBit (E t).val <;> simp [word,maskWord,h]
  refine ⟨word a, word b, signs a, signs b, ?_⟩
  intro s hs
  have reindex (w : ℕ) : corr (word w) (word w) s =
      corr (maskWord (m:=m) w) (maskWord w) (E s) := by
    have h := E.toEquiv.sum_comp (fun t => maskWord (m:=m) w t * maskWord w (t + E s))
    change (∑ t, maskWord w (E t) * maskWord w (E (t+s))) = _
    simp only [map_add]
    exact h
  rw [reindex,reindex,corr_eq_score,corr_eq_score]
  exact_mod_cast congrArg (fun z : ℤ => (z : ZMod m)) (zeroCorr (E s) (fun h => hs (E.map_eq_zero_iff.mp (Fin.ext (by simpa using h)))))

/-- The seed criterion works uniformly at every exponent. -/
theorem seeds_from_masks {p a b : ℕ} [NeZero p] (ho : Odd p) (e : ℕ)
    (zeroCorr : ∀ s : Fin (2*p), s.val ≠ 0 → autocorr (2*p) a s + autocorr (2*p) b s = 0) :
    (∃ t : ℕ, t ≡ 2 [MOD 4] ∧ t ≡ 4*p [MOD p^2] ∧ HasMH (p^e) t) ∧
    (∃ t : ℕ, t ≡ 2 [MOD 4] ∧ t ≡ 8*p [MOD p^2] ∧ HasMH (p^e) t) := by
  apply HadamardGolayInflation.seeds_of_stripes ho e
  intro q _ hq
  obtain ⟨f,g,hf,hg,h⟩ := cyclic_pair (m:=p^e) ho zeroCorr
  exact HadamardOddInflation.expand_pair hq f g hf hg h

/-- The full eventual criterion whenever two is a nonsquare and there is
a periodic Golay pair of length twice the prime. -/
theorem spectrum_of_masks {p a b : ℕ} (hp : p.Prime) (ho : Odd p)
    (hn : ¬ IsSquare (2 : ZMod p)) (e : ℕ) (he : 0 < e)
    (zeroCorr : ∀ s : Fin (2*p), s.val ≠ 0 → autocorr (2*p) a s + autocorr (2*p) b s = 0) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → (HasMH (p^e) n ↔ Even n ∨ IsSquare (n : ZMod (p^e))) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  exact HadamardTwoSeedSpectrum.spectrum hp ho hn e he (seeds_from_masks ho e zeroCorr)

/-- Published integer witnesses settle every positive exponent at these five primes. -/
theorem spectrum {p : ℕ} (hp : p ∈ [13,29,37,61,101]) (e : ℕ) (he : 0 < e) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → (HasMH (p^e) n ↔ Even n ∨ IsSquare (n : ZMod (p^e))) := by
  obtain ⟨a,b,hab⟩ := HadamardGolayData.known p hp
  have props : p.Prime ∧ Odd p ∧ ¬IsSquare (2 : ZMod p) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  exact spectrum_of_masks props.1 props.2.1 props.2.2 e he hab

#print axioms seeds_from_masks
#print axioms spectrum_of_masks
#print axioms spectrum
end HadamardGolayPrimePowers
