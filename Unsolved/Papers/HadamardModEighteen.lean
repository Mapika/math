import Unsolved.Papers.HadamardModNineOdd
import Unsolved.Papers.HadamardPrimePowerAsymptotic
import Unsolved.Papers.HadamardPrimeSquareObstruction

/-!
STATUS: PARTIAL

# Orders of modular Hadamard matrices at nine and eighteen

The all-orders modulus-36 construction handles multiples of four. A Paley
core of order 19 handles the progression two modulo eighteen. Three small
complementary pairs and the regular-square extension give every order ten
modulo 36 after the first. At both moduli a ternary rank obstruction rules
out the nonzero multiples of three modulo nine unless four divides the order.
See TARGETS.md for the dated check against Marrero–Butson, Kuperberg and
Eliahou. The sufficiently large order spectra are stated below.
-/

namespace HadamardModEighteen
open HadamardModular HadamardGoethalsSeidel
open scoped BigOperators

private theorem reduce {m k n : ℕ} (hd : k ∣ m) (h : HasMH m n) : HasMH k n := by
  obtain ⟨H,hs,hg⟩ := (hasMH_iff_integer m n).mp h
  exact (hasMH_iff_integer k n).mpr ⟨H,hs,fun i j => (hg i j).of_dvd (by exact_mod_cast hd)⟩

/-- The negatives in each row of the order-19 Paley core form a translate
of the nine nonzero squares. The row sum is one and the cross products are −1. -/
private theorem two_step {n : ℕ} (hr : n%18=1) (H : HasMH 18 (n+1)) : HasMH 18 (n+19) := by
  let S : Matrix (Fin 19) (Fin 19) (ZMod 18) := fun i j =>
    if (0x30af2 : ℕ).testBit (j-i).val then -1 else 1
  have hs : SignMatrix S := by intro i j; dsimp [S]; split <;> simp
  have hrow : ∀ i, ∑ t, S i t=1 := by decide +kernel
  have hpair : ∀ i j, i≠j → ∑ t, S i t*S j t = -1 := by decide +kernel
  have hn : (n:ZMod 18) = 1 := (ZMod.natCast_eq_natCast_iff n 1 18).mpr hr
  simpa using extend_sign H S hs hrow (by simpa [hn] using hpair) (by decide)

/-- Every order two modulo eighteen, starting at two. -/
theorem two_mod_eighteen {n : ℕ} (hr : n%18=2) : HasMH 18 n := by
  have build (k : ℕ) : HasMH 18 (18*k+2) := by
    induction k with
    | zero => exact HadamardEvenSeed.order_two _
    | succ k ih =>
      convert two_step (n:=18*k+1) (by omega) ih using 1; omega
  convert build (n/18) using 1; omega

private def word {k : ℕ} (mask : ℕ) (i : Fin k) : ZMod 18 :=
  if mask.testBit i.val then -1 else 1

private theorem pair {k : ℕ} [NeZero k] (a b : ℕ)
    (h : ∀ s : Fin k, s ≠ 0 → corr (word a) (word a) s + corr (word b) (word b) s = 0) :
    HasMH 18 (2*k) := by
  have sign (c : ℕ) : IsSign (word (k:=k) c) := by intro i; dsimp [word]; split <;> simp
  simpa using construct_pair (sign a) (sign b) h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- The remaining small orders in the class ten modulo 36 are supplied by
two-circulant arrays with periods 23, 41 and 59. -/
private theorem ten_seeds {n : ℕ} (hn : n=46 ∨ n=82 ∨ n=118) : HasMH 18 n := by
  rcases hn with rfl | rfl | rfl
  · exact pair (k:=23) 0x5335e 0x7ffffe (by decide +kernel)
  · exact pair (k:=41) 0x20040f4442 0x177f69f7cde (by decide +kernel)
  · exact pair (k:=59) 0x22b62183e7b92ba 0x7fffffffffffffe (by decide +kernel)

/-- Every order ten modulo 36 from 46 onward. -/
theorem ten_mod_thirty_six {n : ℕ} (hr : n%36=10) (hn : 10<n) : HasMH 18 n := by
  by_cases hl : n<126
  · apply ten_seeds; omega
  have base := reduce (show 9 ∣ 36 by decide)
    (HadamardModThirtySix.all_multiples_of_four (n-126) (by omega))
  have first := HadamardModNineOdd.one_step (n:=n-126) (by omega) base
  have second := HadamardModNineOdd.one_step (n:=n-126+63) (by omega) first
  apply HadamardPrimePowerAsymptotic.even_modulus_lift (m:=9) (by decide) ⟨n/2,by omega⟩
  convert second using 1; omega

/-- The small isolated orders in the class seven modulo nine are handled
separately. All remaining admissible even classes have elementary or
explicit constructions above order 14. -/
theorem even_nonseven {n : ℕ} (hn : 14<n) (hev : Even n) (hseven : n%9≠7)
    (hadm : ¬ 3 ∣ n ∨ 9∣n ∨ 4∣n) : HasMH 18 n := by
  obtain ⟨k,hk⟩ := hev
  by_cases hf : 4∣n
  · exact reduce (by decide : 18∣36) (HadamardModThirtySix.all_multiples_of_four n hf)
  have alt : n%18=0 ∨ n%18=2 ∨ n%18=4 ∨ n%18=8 ∨ n%36=10 ∨ n%18=14 := by
    have hr : n = n%36 + 36*(n/36) := (Nat.mod_add_div n 36).symm
    generalize hx : n%36 = x at hr ⊢
    have hx' : x<36 := hx ▸ Nat.mod_lt n (by decide)
    interval_cases x <;> omega
  rcases alt with h|h|h|h|h|h
  · exact base_zero _ ((ZMod.natCast_eq_zero_iff n 18).mpr (by omega))
  · exact two_mod_eighteen h
  · exact base_four _ ((ZMod.natCast_eq_natCast_iff n 4 18).mpr h)
  · have half : HasMH 9 k := base_four _ ((ZMod.natCast_eq_natCast_iff k 4 9).mpr (by change k%9=4; omega))
    simpa only [pow_one,two_mul,← hk] using binary_lift half 1
  · exact ten_mod_thirty_six h (by omega)
  · convert HadamardModThirtySix.half_order (k:=k) (by omega) (by omega) using 1; omega

/-- For any even modulus, an order exceeding one must be even. -/
theorem even_of_even_modulus {m n : ℕ} (hm : 2∣m) (hn : 1<n) (h : HasMH m n) :
    Even n := by
  obtain ⟨A,ha⟩ := reduce hm h
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,hn⟩
  have hs (r t : Fin n) : A r t = 1 := by
    rcases ha.sign r t with e|e
    · exact e
    · exact e.trans (by decide)
  have hz := ha.orthogonal i j (by intro e; have := congrArg Fin.val e; simp [i,j] at this)
  simp [hs] at hz
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff n 2).mp hz)

private theorem necessary_nine {n : ℕ} (H : HasMH 9 n) :
    (¬ 3 ∣ n ∨ 9∣n ∨ 4∣n) ∧ (Even n ∨ n%3≠2) := by
  constructor
  · by_cases h : 3∣n
    · by_cases h' : 9∣n
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (HadamardPrimeSquareObstruction.four_dvd_order
          (p:=3) (by decide) (by decide) h h' H))
    · exact Or.inl h
  · by_cases he : Even n
    · exact Or.inl he
    · right
      intro hr
      have odd : Odd n := Nat.not_even_iff_odd.mp he
      have hs := square_of_odd (reduce (by decide : 3∣9) H) odd
      have hz : (n:ZMod 3)=2 := (ZMod.natCast_eq_natCast_iff n 2 3).mpr hr
      rw [hz] at hs
      exact (show ¬ IsSquare (2:ZMod 3) by decide) hs

/-- At modulus eighteen the only excluded even residue classes for
sufficiently large orders are six and thirty modulo 36. -/
theorem spectrum_eighteen {n : ℕ} (hl : 15984≤n) :
    HasMH 18 n ↔ Even n ∧ n%36≠6 ∧ n%36≠30 := by
  constructor
  · intro H
    have he := even_of_even_modulus (by decide : 2∣18) (by omega) H
    have adm := (necessary_nine (reduce (by decide : 9∣18) H)).1
    exact ⟨he,by omega,by omega⟩
  · rintro ⟨he,h₆,h₃₀⟩
    by_cases h : n%9=7
    · exact HadamardPrimePowerAsymptotic.even_modulus_lift (m:=9) (by decide) he
        (HadamardModNineOdd.large_unit_square (Or.inr h) hl)
    · apply even_nonseven (by omega) he h
      obtain ⟨k,hk⟩ := he
      omega

/-- At modulus nine, odd orders eventually occur exactly in the classes
zero, one, four and seven. Even orders have the same spectrum as at eighteen. -/
theorem spectrum_nine {n : ℕ} (hl : 15984≤n) : HasMH 9 n ↔
    (Even n ∧ n%36≠6 ∧ n%36≠30) ∨ n%9=0 ∨ n%9=1 ∨ n%9=4 ∨ n%9=7 := by
  constructor
  · intro H
    obtain ⟨h,h'⟩ := necessary_nine H
    by_cases he : Even n
    · exact Or.inl ⟨he,by omega,by omega⟩
    · right
      have hmod := h'.resolve_left he
      have odd := Nat.not_even_iff_odd.mp he
      obtain ⟨k,hk⟩ := odd
      omega
  · rintro (he|h|h|h|h)
    · exact reduce (by decide : 9∣18) ((spectrum_eighteen hl).mpr he)
    · exact base_zero n ((ZMod.natCast_eq_zero_iff n 9).mpr (by omega))
    · exact HadamardModNineOdd.large_unit_square (Or.inl h) hl
    · exact base_four n ((ZMod.natCast_eq_natCast_iff n 4 9).mpr h)
    · exact HadamardModNineOdd.large_unit_square (Or.inr h) hl

/-- In particular the two forbidden even classes are impossible at
every order, including those below the sufficient bound. -/
theorem excluded {m n : ℕ} (hm : 9 ∣ m) (hn : n%36=6 ∨ n%36=30) : ¬ HasMH m n := by
  intro H
  have h := (necessary_nine (reduce hm H)).1
  omega

#print axioms spectrum_nine
#print axioms spectrum_eighteen
#print axioms excluded
#print axioms two_mod_eighteen
#print axioms ten_mod_thirty_six
#print axioms even_nonseven

end HadamardModEighteen
