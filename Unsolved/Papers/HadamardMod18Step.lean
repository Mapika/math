import Unsolved.Papers.HadamardMaskCheck

/-!
STATUS: PARTIAL

# A seven-block modular design of size 109

Three cyclic (15,7,3) designs and four regular Hadamard matrices of size
16 supply the diagonal blocks. The off-diagonal blocks are constant.
The two exact coefficient checks give Kuperberg's increment 108 at both
moduli nine and eighteen. Bits encode negative entries.
-/

namespace HadamardMod18Step
open HadamardModular HadamardGoethalsSeidel HadamardMaskCheck

private def groupIndex (i : ℕ) := if i < 45 then i/15 else 3 + (i-45)/16

private def localIndex (i : ℕ) := if i < 45 then i%15 else (i-45)%16

/-- The switched signs of the seven-by-seven array of blocks. -/
private def macroMask : Array ℕ := #[26,97,124,94,62,109,117]

private def negative (i j : ℕ) : Bool :=
  let g := groupIndex i
  let h := groupIndex j
  let a := localIndex i
  let b := localIndex j
  let flip := macroMask[g]!.testBit h
  if g != h then flip
  else if g < 3 then flip != (3786 : ℕ).testBit ((a+15-b)%15)
  else flip != ((a/4 == b/4) != (a%4 == b%4))

private def masks : Array ℕ := ((List.range 109).map fun i =>
  (List.range 109).foldr (fun j n => (n <<< 1) ||| (negative i j).toNat) 0).toArray

private def row (i : Fin 109) : ℕ := masks[i.val]!

private theorem sums : ∀ i : Fin 109, score 109 (row i) 0 = -35 ∨
    score 109 (row i) 0 = 1 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem pairs : ∀ i j : Fin 109, i ≠ j →
    score 109 (row i) (row j) ∈ ([-51,-15,21,93] : List ℤ) := by decide +kernel

/-- At either modulus the 109-by-109 design extends a seed by 108. -/
theorem step {m n : ℕ} (hm : m=9 ∨ m=18) (hn : (n:ZMod m)=16)
    (h : HasMH m n) : HasMH m (n+108) := by
  cases n with
  | zero => rcases hm with rfl|rfl <;> contradiction
  | succ n =>
    let S (i j : Fin 109) : ZMod m := maskWord (row i) j
    have hs : SignMatrix S := by
      intro i j; dsimp [S,maskWord]; split <;> simp
    have hr (i) : ∑ j, S i j = 1 := by
      have h := dot_eq_score m 109 (row i) 0
      have hh : (score 109 (row i) 0 : ZMod m) = 1 := by
        rcases hm with rfl|rfl <;> rcases sums i with eq|eq <;> rw [eq] <;> decide
      simpa [S,maskWord,hh] using h
    have hp (i j : Fin 109) (hij : i ≠ j) : ∑ k, S i k * S j k = -(n:ZMod m) := by
      change (∑ k : Fin 109, maskWord (row i) k * maskWord (row j) k : ZMod m) = _
      rw [dot_eq_score]
      have he := pairs i j hij
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      have hn' : (n:ZMod m) = 15 := by push_cast at hn; linear_combination hn
      rw [hn']
      rcases hm with rfl|rfl <;> rcases he with eq|eq|eq|eq <;> rw [eq] <;> decide
    have hc : (Fintype.card (Fin 109) : ZMod m) = 1 := by
      rw [Fintype.card_fin]; rcases hm with rfl|rfl <;> decide
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using extend_sign h S hs hr hp hc

#print axioms step

end HadamardMod18Step
