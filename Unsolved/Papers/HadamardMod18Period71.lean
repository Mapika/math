import Unsolved.Papers.HadamardGoethalsSeidel

/-!
STATUS: PARTIAL

# A period-71 complementary pair modulo eighteen

The two supports are unions of orbits of multiplication by five in ℤ/71.
Their complete periodic correlations give a two-circulant sign matrix.
-/

namespace HadamardMod18Period71
open HadamardModular HadamardGoethalsSeidel

private def word (bits : ℕ) (i : Fin 71) : ZMod 18 :=
  if bits.testBit i.val then -1 else 1

private theorem sign (bits : ℕ) : IsSign (word bits) := by
  intro x
  dsimp [word]
  split <;> simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem order142 : HasMH 18 142 := by
  let a := word 0x28640130ac28021e2
  let b := word 0x4404064921611ec55c
  have h : ∀ s : Fin 71, s ≠ 0 → corr a a s + corr b b s = 0 := by
    decide +kernel
  simpa using construct_pair (sign _) (sign _) h

#print axioms order142

end HadamardMod18Period71
