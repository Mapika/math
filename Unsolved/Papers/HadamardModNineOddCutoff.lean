import Unsolved.Papers.HadamardMod18Step
import Unsolved.Papers.HadamardModEighteen

/-!
STATUS: PARTIAL

# A sufficient cutoff of 1232 for the odd-order spectrum at modulus nine

The six elementary tensor products 13 × (13 + 18j), 0 ≤ j < 6,
cover all the odd residues seven modulo nine, modulo the increment 108.
-/

namespace HadamardModNineOddCutoff
open HadamardModular

private theorem family (b : ℕ) (hb : b%9=4) (j : ℕ) : HasMH 9 (13*b+108*j) := by
  induction j with
  | zero =>
    simpa using tensor (base_four 13 (by decide) : HasMH 9 13)
      (base_four b ((ZMod.natCast_eq_natCast_iff b 4 9).mpr hb))
  | succ j h =>
    have hr : ((13*b+108*j : ℕ) : ZMod 9) = 16 :=
      (ZMod.natCast_eq_natCast_iff _ 16 9).mpr (show (13*b+108*j)%9=16%9 by omega)
    simpa [Nat.mul_succ, Nat.add_assoc] using HadamardMod18Step.step (Or.inl rfl) hr h

/-- This sufficient bound need not be sharp. -/
theorem seven {n : ℕ} (hn : n%18=7) (hl : 1232≤n) : HasMH 9 n := by
  have hr : n % 108 = 7 ∨ n % 108 = 25 ∨ n % 108 = 43 ∨ n % 108 = 61 ∨
      n % 108 = 79 ∨ n % 108 = 97 := by omega
  rcases hr with h|h|h|h|h|h
  · convert family 67 (by decide) ((n-871)/108) using 1; omega
  · convert family 85 (by decide) ((n-1105)/108) using 1; omega
  · convert family 103 (by decide) ((n-1339)/108) using 1; omega
  · convert family 13 (by decide) ((n-169)/108) using 1; omega
  · convert family 31 (by decide) ((n-403)/108) using 1; omega
  · convert family 49 (by decide) ((n-637)/108) using 1; omega

/-- Inflate a smaller witness by an odd order congruent to one modulo
nine, preserving its order class, to apply the existing necessity theorem. -/
private theorem necessary {n : ℕ} (hn : Odd n) (H : HasMH 9 n) :
    n%9=0 ∨ n%9=1 ∨ n%9=4 ∨ n%9=7 := by
  have lift := tensor H (HadamardModNineOdd.one_all (n:=15985) (by decide) (by decide))
  obtain ⟨j,hj⟩ := hn
  have alt := (HadamardModEighteen.spectrum_nine (n:=n*15985) (by omega)).mp lift
  have modnine : (n*15985)%9=n%9 := by rw [Nat.mul_mod]; norm_num
  rw [modnine] at alt
  exact alt.resolve_left fun ⟨⟨k,hk⟩,_,_⟩ => by omega

theorem odd_spectrum {n : ℕ} (hn : Odd n) (hl : 1232≤n) :
    HasMH 9 n ↔ n%9=0 ∨ n%9=1 ∨ n%9=4 ∨ n%9=7 := by
  refine ⟨necessary hn, ?_⟩
  rintro (h|h|h|h)
  · exact base_zero n ((ZMod.natCast_eq_zero_iff n 9).mpr (by omega))
  · exact HadamardModNineOdd.one_all h (by omega)
  · exact base_four n ((ZMod.natCast_eq_natCast_iff n 4 9).mpr h)
  · obtain ⟨j,hj⟩ := hn
    exact seven (by omega) hl

#print axioms seven
#print axioms odd_spectrum

end HadamardModNineOddCutoff
