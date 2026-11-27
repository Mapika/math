import Unsolved.Papers.HadamardPrimeClasses
import Unsolved.Papers.HadamardEvenSeed
import Unsolved.Papers.HadamardPrimitiveRoot
import Unsolved.Papers.HadamardPrimitiveProjectiveSeed

/-!
# Kuperberg's Conjecture 5.1 on modular Hadamard matrices

Vivian Kuperberg, *Hadamard matrices modulo p and small modular Hadamard
matrices*, Journal of Combinatorial Designs 24 (2016), Conjecture 5.1,
https://doi.org/10.1002/jcd.21522. For each odd prime modulus, the
determinant condition is sufficient at every sufficiently large order.
The pinned upstream library contains no declaration of this modular
conjecture. The final theorem uses integer sign matrices and an
entrywise integer Gram congruence, as in the paper.

Kline’s Theorem D (21 November 2026) covers the odd primes outside one
modulo eight, with zero counted as a square. The all-prime theorem below
also covers the remaining class.
https://doi.org/10.5281/zenodo.24421216
-/

namespace HadamardPrimeAsymptotic

/-- For every odd prime there is a nonsquare seed of order two modulo four. -/
theorem nonsquare_even_seed {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    HadamardPrimeClasses.HasEvenNonsquare p := by
  by_cases h1 : p%8=1
  · obtain ⟨c,hc,hs,hn⟩ := HadamardPrimitiveRoot.exists_primitive_square_shift h1
    obtain ⟨n,H,h4,hr⟩ := HadamardPrimitiveProjectiveSeed.nonsquare_seed hp c hc hs hn
    exact ⟨n,h4,hr,H⟩
  · have hodd := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
    exact HadamardEvenSeed.nonsquare_seed (by omega)

/-- Kuperberg's conjecture in the residue-matrix formulation. -/
theorem classification {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (HadamardModular.HasMH p n ↔ Even n ∨ IsSquare (n : ZMod p)) :=
  HadamardPrimeClasses.classification_of_seed hp (nonsquare_even_seed hp)

/-- The integer formulation of Conjecture 5.1. The threshold may depend on
the prime. The condition includes zero among the squares. -/
theorem kuperberg_conjecture (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((∃ H : Matrix (Fin n) (Fin n) ℤ,
        (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, (H * H.transpose) i j ≡ (if i = j then (n : ℤ) else 0) [ZMOD p]) ↔
        Even n ∨ IsSquare (n : ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨N,hN⟩ := classification (show 2 < p by have := hp.two_le; omega)
  exact ⟨N,fun n hn => (HadamardModular.hasMH_iff_integer p n).symm.trans (hN n hn)⟩

#print axioms classification
#print axioms kuperberg_conjecture

end HadamardPrimeAsymptotic
