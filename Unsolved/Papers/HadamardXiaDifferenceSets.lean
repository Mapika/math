import Unsolved.Papers.HadamardXiaSets
import Unsolved.Papers.HadamardAllModuliInputs

/-!
STATUS: KNOWN

# The hypothesis `HadamardAllModuli.XiaDifferenceSets` holds

Source: M. Xia, T. Xia, J. Seberry and G. Zuo, *A new method for constructing
T-matrices*, Australas. J. Combin. 32 (2005) 61–78, Theorem 6 and the remark on
even multiplicities before Theorem 7.

`HadamardAllModuli.XiaDifferenceSets` (in `HadamardAllModuliInputs.lean`) is the
published statement that for every prime `q ≡ 3 (mod 8)` the group
`ZMod q × ZMod q` carries four subsets of size `q (q - 1) / 2` with even point
multiplicities and joint difference count `q (q - 2)`. It is proved in
`HadamardXiaSets.xia_sets`; this file only matches that theorem with the
definition, so that the definition is referenced and not restated. The written
proof is `search/Wiki2/xia_difference_sets_blueprint.md` and the exact replay
is `search/Wiki2/xia_difference_sets_check.py`. This is a formalization of a
published theorem; nothing here is new.
-/

namespace HadamardXiaDifferenceSets

/-- Theorem 6 of Xia, Xia, Seberry and Zuo for primes, as the hypothesis used by
`HadamardAllModuli.integer_matrices_of_xia`. -/
theorem xiaDifferenceSets : HadamardAllModuli.XiaDifferenceSets :=
  fun q _ h => HadamardXiaSets.xia_sets q h

#print axioms xiaDifferenceSets
end HadamardXiaDifferenceSets
