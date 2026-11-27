import Unsolved.Papers.HadamardWeighingMinor
import Unsolved.Papers.HadamardSixteenSeeds

/-!
# Ordinary progression starters suffice for a modular tail

At quarter-order c*k in a fixed class of k modulo 2M, an ordinary
starter in each required binary refinement of that class gives
every sufficiently large order in the class. The weighing template
has power-of-two size, so the refinement has the same odd primes.
-/

namespace HadamardWeighingProgressions
open HadamardModular HadamardMinorExtension HadamardWeighingMinor

/-- A sufficiently large ordinary Hadamard matrix supplies a specified
sign pattern after reduction to any modulus. -/
theorem marked_of_ordinary {M n s : ℕ} (H : HasMH 0 n)
    (C : Matrix (Fin s) (Fin s) ℤ) (sc : ∀ i j,C i j=1 ∨ C i j= -1)
    (large : HadamardFixedPattern.threshold s ≤ n) : Marked M n C := by
  obtain ⟨A,hs,hg⟩ := (hasMH_iff_integer ..).mp H
  have gram : A*A.transpose=(n:ℤ) • 1 := by
    ext i j
    simpa [Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] using hg i j
  obtain ⟨row,col,minor⟩ := HadamardFixedPattern.embeds_of_row_gram A C hs sc gram large
  refine ⟨fun i j => (A i j : ZMod M),⟨?_,?_⟩,row,col,?_⟩
  · intro i j; rcases hs i j with e|e <;> simp [e]
  · intro i j ne
    have hz : ∑ t,A i t*A j t=0 := by simpa [Matrix.mul_apply,ne] using hg i j
    simpa using congrArg (Int.castRingHom (ZMod M)) hz
  · intro i j; exact congrArg (Int.castRingHom (ZMod M)) (minor i j)

/-- With a power-of-two refinement, arbitrarily large ordinary
starters turn into an entire tail of the original modular progression. -/
theorem class_tail {M c : ℕ} (hm : 0<M) (hc : 0<c) (r : ℕ)
    (seeds : ∀ d z : ℕ, z≡r [MOD 2*M] → ∀ bound : ℕ,
      ∃ k : ℕ, bound<k ∧ k≡z [MOD 2^d*(2*M)] ∧ HasMH 0 (4*c*k)) :
    ∃ B : ℕ, ∀ k : ℕ, B≤k → k≡r [MOD 2*M] → HasMH M (4*c*k) := by
  let l := c*r
  let s := 2^l
  let D := s*(2*M)
  have Dpos : 0<D := by dsimp [D,s]; positivity
  have divides : 2*M∣D := dvd_mul_left _ _
  obtain ⟨W,C,sc,support,gram⟩ := exists_template l
  obtain ⟨B,hB⟩ := HadamardSemigroup.finite_class_threshold
    (P:=fun k => HasMH M (4*c*k)) Dpos (fun z => z.val≡r [MOD 2*M]) (by
      intro z zr
      obtain ⟨k,large,refined,H⟩ := seeds l z.val zr (HadamardFixedPattern.threshold s)
      have le : HadamardFixedPattern.threshold s ≤ 4*c*k :=
        large.le.trans (Nat.le_mul_of_pos_left k (by positivity))
      have initial := marked_of_ordinary (M:=M) H C sc le
      have congr := (((refined.of_dvd divides).trans zr).of_mul_left 2).mul_left (4*c)
      have balance : ((4*c*k:ℕ):ZMod M)=4*l := by
        simpa [l,mul_assoc] using (ZMod.natCast_eq_natCast_iff ..).mpr congr
      have grow (j : ℕ) : Marked M (4*c*k+s*M*j) C := by
        induction j with
        | zero => simpa using initial
        | succ j ih =>
          have same : ((4*c*k+s*M*j:ℕ):ZMod M)=4*l := by
            simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_mul,add_zero]
              using balance
          simpa only [Nat.mul_succ,Nat.add_assoc] using step support gram same ih
      refine ⟨k,fun n kn nz => ?_⟩
      obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add kn).mp (refined.trans nz.symm)
      have size : 4*c*k+s*M*(8*c*t)=4*c*n := by rw [ht]; change 4*c*k+s*M*(8*c*t)=4*c*(k+s*(2*M)*t); ring
      exact size ▸ (grow (8*c*t)).hasMH)
  exact ⟨B,fun k hk kr => hB k hk (((Nat.mod_modEq k D).of_dvd divides).trans kr)⟩

#print axioms marked_of_ordinary
#print axioms class_tail
end HadamardWeighingProgressions
