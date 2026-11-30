import Unsolved.Papers.HadamardGoethalsSeidel

/-!
STATUS: PARTIAL

# Two 18-modular seeds for the modulus-36 construction

A pair of sign functions on the additive group of the affine plane of
order five gives a matrix of size 50; a pair of cyclic sign functions
of period 43 gives size 86. The matrices are 18-modular. These two seeds
start the projective-plane recurrence needed at modulus 36. The mask
bits are the negative positions, numbered from zero.
-/

namespace HadamardMod36PairSeeds
open HadamardModular HadamardGoethalsSeidel

private def word {G : Type*} (index : G → ℕ) (bits : ℕ) (x : G) : ZMod 18 :=
  if bits.testBit (index x) then -1 else 1

private theorem word_sign {G : Type*} (index : G → ℕ) (bits : ℕ) :
    IsSign (word index bits) := by
  intro x
  cases he : bits.testBit (index x) <;> simp [word,he]

private def planeIndex (x : Fin 5 × Fin 5) := x.1.val+5*x.2.val

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- The two supports have sizes seven and three. Each nonzero difference
of the 25-element group occurs exactly twice across them. -/
theorem order50 : HasMH 18 50 := by
  let a := word planeIndex 0x408a7
  let b := word planeIndex 0x401001
  have h : ∀ s : Fin 5 × Fin 5, s ≠ 0 → corr a a s + corr b b s = 0 := by
    decide +kernel
  simpa using construct_pair (word_sign planeIndex _) (word_sign planeIndex _) h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- A complementary pair modulo 18 in the cyclic group of order 43. -/
theorem order86 : HasMH 18 86 := by
  let a := word (Fin.val (n:=43)) 0x53562b01be6
  let b := word (Fin.val (n:=43)) 0x7edf3ffffbc
  have h : ∀ s : Fin 43, s ≠ 0 → corr a a s + corr b b s = 0 := by
    decide +kernel
  simpa using construct_pair (word_sign _ _) (word_sign _ _) h

#print axioms order50
#print axioms order86
end HadamardMod36PairSeeds
