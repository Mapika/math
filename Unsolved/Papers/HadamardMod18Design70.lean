import Unsolved.Papers.HadamardMaskCheck

/-!
STATUS: PARTIAL

# Order 70 modulo eighteen from a symmetric design

The 69-point design has four fixed points and five cycles of length 13.
The ordinary intersection numbers of its translated blocks are checked
again over the integers. A border of positive signs gives order 70.
See `search/Wiki2/hadamard_mod_18_order34.md` for the design conventions
and the comparison with the published orbit description.
-/

namespace HadamardMod18Design70

open HadamardModular HadamardGoethalsSeidel HadamardMaskCheck

/-- The first four points are fixed by translation. The last five
13-point groups are numbered from zero; rotation permutes the first four. -/
private def groupMask (idx shift : ℕ) (entries : List ℕ) : ℕ :=
  entries.foldl (fun acc j => acc ||| (1 <<< (4 + 13*idx + (j+shift)%13))) 0

private def block (i : ℕ) : ℕ :=
  if i < 4 then 15 ||| (8191 <<< (4+13*i))
  else if i < 56 then
    let r := (i-4)/13
    let j := (i-4)%13
    (1 <<< r) ||| groupMask r j [1,3,9] |||
      groupMask ((r+1)%4) j [2,6,5] ||| groupMask ((r+2)%4) j [4,12,10] |||
      groupMask ((r+3)%4) j [8,11,7] ||| groupMask 4 j [0,4,10,12]
  else
    let j := i-56
    let b := [0,1,3,9]
    groupMask 0 j b ||| groupMask 1 j b ||| groupMask 2 j b |||
      groupMask 3 j b ||| groupMask 4 j [0]

/-- The last row and column supply the all-positive border. -/
private def masks : Array ℕ := ((List.range 69).map block ++ [0]).toArray
private def row (i : Fin 70) : ℕ := masks[i.val]!

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem order70 : HasMH 18 70 := by
  refine ⟨fun i j => maskWord (row i) j, ?_, ?_⟩
  · intro i j
    simp only [maskWord]
    split <;> simp
  · have counts : ∀ i j : Fin 70, i ≠ j →
        score 70 (row i) (row j) = if i.val = 69 ∨ j.val = 69 then 36 else 18 := by
      decide +kernel
    intro i j hij
    rw [dot_eq_score, counts i j hij]
    split <;> decide

#print axioms order70

end HadamardMod18Design70
