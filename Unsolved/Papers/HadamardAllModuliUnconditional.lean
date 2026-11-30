import Unsolved.Papers.HadamardXiaDifferenceSets

/-!
STATUS: NEW (the order divisor four at every modulus — Kline's Theorem G,
21 November 2026, gives every modulus at all sufficiently large orders divisible
by a power of two that depends on the modulus, and his Theorems C–F and H give
divisor four at special moduli and progressions;
https://doi.org/10.5281/zenodo.24421216)

# Modular Hadamard matrices at every modulus, with no external hypothesis

Source. Jeffery Kline, *Modular Hadamard matrices at large orders* (21 November
2026, §1.3 "What remains open"), names "the asymptotic m-modular conjecture,
that an MH(n,m) exists for all large n ≡ 0 (mod 4), for general m" as open.
That is the statement proved here. The m-modular Hadamard conjecture of
Eliahou and Kervaire asks for every order divisible by four; it is not settled
here for general `M`, and measured against it this theorem is an asymptotic
partial result with a threshold that is not effective.

Credit for partial results posted independently on 27 November 2026: the Lean
repository of 4ndrxxs proves all large multiples of four for odd moduli with at
most two prime factors and for moduli `4 * p^a * q^d`
(https://github.com/4ndrxxs/formal-combinatorics), and Li claims the moduli 128
and 256 at every multiple of four (https://doi.org/10.5281/zenodo.24590879).

For every fixed positive modulus `M`, every sufficiently large multiple of four
is the order of an `M`-modular Hadamard matrix: a matrix `H` with entries `1`
and `-1` such that `H * Hᵀ ≡ n I` entrywise modulo `M`. The threshold depends on
`M` and is not computed. When four divides `M`, the orders above the threshold
are exactly the multiples of four.

The statements are those of `HadamardAllModuli.integer_matrices_of_xia`,
`eventual_iff_of_xia` and `ordinary_progression_of_xia` in
`HadamardAllModuliInputs.lean`, with their hypothesis `XiaDifferenceSets`
discharged by `HadamardXiaDifferenceSets.xiaDifferenceSets`. That hypothesis is
a published theorem (M. Xia, T. Xia, J. Seberry and G. Zuo, *A new method for
constructing T-matrices*, Australas. J. Combin. 32 (2005) 61–78, Theorem 6 and
the remark before Theorem 7); its Lean proof in `HadamardXiaSets.lean` is a
formalization of a known result and is labelled so. What is claimed as new here
is the theorem about modular Hadamard matrices, whose written proof is
`search/Wiki2/hadamard_all_moduli.md`. Every step is now checked by Lean, so the
result no longer rests on the printed paper.

Idea of the proof. The supplementary difference sets give T-matrices of order
`q²` for primes `q ≡ 3 (mod 8)`. Their product with four-block Paley matrices
gives ordinary Hadamard matrices of order `4k` with `k` arbitrarily large in
every residue class modulo any fixed `D` (`ordinary_progression` below). An
extension argument at the fixed modulus then reaches every sufficiently large
multiple of four.

Literature check, 27 November 2026: recorded in `TARGETS.md` under "Targets
opened on the evening of 27 November 2026", with the independent review. The
reviewer found no earlier proof in Kline's deposit and repository, the modular
literature (Eliahou–Kervaire, Lee–Szöllősi, Kuperberg, the October 2026 survey),
the asymptotic and density results for ordinary Hadamard matrices (Seberry, de
Launey, de Launey–Gordon), or Zenodo, arXiv and GitHub listings up to
27 November 2026. MathSciNet, zbMATH and Google Scholar were not searched. The
ordinary Hadamard conjecture (exact orthogonality at every multiple of four) is
not addressed and remains open.
-/

namespace HadamardAllModuliUnconditional
open HadamardModular HadamardAllModuli

/-- Ordinary Hadamard matrices of order `4 * k` exist with `k` arbitrarily large
in every residue class modulo every positive `D`. -/
theorem ordinary_progression {D : ℕ} (hd : 0<D) (r bound : ℕ) :
    ∃ k : ℕ, bound<k ∧ k≡r [MOD D] ∧ HasMH 0 (4*k) :=
  ordinary_progression_of_xia HadamardXiaDifferenceSets.xiaDifferenceSets hd r bound

/-- For every positive modulus `M`, every sufficiently large multiple of four is
the order of an `M`-modular Hadamard matrix. -/
theorem integer_matrices {M : ℕ} (hm : 0<M) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → 4∣n →
      ∃ H : Matrix (Fin n) (Fin n) ℤ, (∀ i j,H i j=1 ∨ H i j= -1) ∧
        ∀ i j,(H*H.transpose) i j ≡ (if i=j then (n:ℤ) else 0) [ZMOD M] :=
  integer_matrices_of_xia HadamardXiaDifferenceSets.xiaDifferenceSets hm

/-- When four divides the modulus, the orders above the threshold are exactly
the multiples of four. -/
theorem eventual_iff {M : ℕ} (hm : 0<M) (four : 4∣M) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH M n ↔ 4∣n) :=
  eventual_iff_of_xia HadamardXiaDifferenceSets.xiaDifferenceSets hm four

#print axioms ordinary_progression
#print axioms integer_matrices
#print axioms eventual_iff
end HadamardAllModuliUnconditional
