import Unsolved.Papers.HadamardGoethalsSeidel
import Unsolved.Papers.HadamardMaskWeight

/-!
# Checking cyclic sign words with population counts

The inner product of two signed bit strings is their length minus twice the
number of disagreements. A cyclic shift is computed by two integer shifts.
These identities reduce the Goethals–Seidel condition to modular arithmetic
on the four population counts for each displacement.
-/

namespace HadamardMaskCheck

open HadamardGoethalsSeidel HadamardModular
open scoped BigOperators

/-- The signed inner product of the low `n` bits. -/
def score (n a b : ℕ) : ℤ := (n : ℤ) - 2 * weight n (a ^^^ b)

theorem dot_eq_score (m n a b : ℕ) :
    ∑ i : Fin n, maskWord a i * maskWord b i = (score n a b : ZMod m) := by
  have bit (i : Fin n) : maskWord a i * maskWord b i =
      1 - 2 * ((((a ^^^ b).testBit i.val).toNat : ℕ) : ZMod m) := by
    rw [Nat.testBit_xor]
    cases ha : a.testBit i.val <;> cases hb : b.testBit i.val <;> norm_num [maskWord, ha, hb]
  simp only [bit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  norm_cast
  simp [score, ← sum_bits]

/-- The low `n` bits of the right cyclic shift by `s < n`. -/
def rotate (n x s : ℕ) : ℕ := ((x % 2^n) >>> s) ||| (x <<< (n-s))

/-- A bit of the rotated mask gives the sign at the translated index. -/
theorem rotate_bit {n : ℕ} (a : ℕ) (s i : Fin n) :
    (rotate n a s.val).testBit i.val = a.testBit (i+s).val := by
  rw [rotate, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow, Fin.val_add_eq_ite]
  by_cases h : n ≤ i.val+s.val
  · have h1 : ¬s.val+i.val < n := by omega
    have h2 : n-s.val ≤ i.val := by omega
    simp [h,h1,h2,show i.val-(n-s.val) = i.val+s.val-n by have := s.isLt; omega]
  · have h1 : s.val+i.val < n := by omega
    have h2 : ¬n-s.val ≤ i.val := by omega
    simp [h,h1,h2]
    rw [Nat.add_comm]

theorem corr_eq_score {m n : ℕ} [NeZero n] (a : ℕ) (s : Fin n) :
    corr (maskWord a) (maskWord a) s = (score n a (rotate n a s.val) : ZMod m) := by
  rw [← dot_eq_score, corr]
  apply Finset.sum_congr rfl
  intro i _
  simp [maskWord, rotate_bit]

/-- Integer signed autocorrelation at a cyclic displacement. -/
def autocorr (n a s : ℕ) : ℤ := score n a (rotate n a s)

/-- Finite criterion amenable to kernel computation even for long words. -/
def check (m n a b c d : ℕ) [NeZero n] : Prop :=
  ∀ s : Fin n, s ≠ 0 →
    (autocorr n a s + autocorr n b s + autocorr n c s + autocorr n d s) % m = 0

instance (m n a b c d : ℕ) [NeZero n] : Decidable (check m n a b c d) :=
  inferInstanceAs (Decidable (∀ s : Fin n, s ≠ 0 → _))

/-- A packed integer certificate verifies a modular Hadamard construction. -/
theorem of_masks {m n : ℕ} [NeZero n] (a b c d : ℕ) (h : check m n a b c d) :
    HasMH m (4*n) := by
  apply HadamardGoethalsSeidel.of_masks a b c d
  intro s hs
  simp only [corr_eq_score]
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr (Int.dvd_of_emod_eq_zero (h s hs))
  simpa [autocorr] using hz

#print axioms of_masks

end HadamardMaskCheck
