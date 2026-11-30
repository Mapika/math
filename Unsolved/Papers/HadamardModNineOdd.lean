import Unsolved.Papers.HadamardModThirtySix
import Unsolved.Papers.HadamardMaskOrbit

/-!
STATUS: PARTIAL

# Odd orders for modular Hadamard matrices modulo nine

Marrero–Butson (https://doi.org/10.4153/CJM-1972-114-7) covers
the elementary residues zero and four. For the other unit-square residues,
the regular square of the ordinary order-eight matrix and an explicit
cyclic modular design extend suitable orders.
The dated source check and the precise subproblem are in TARGETS.md.
-/

namespace HadamardModNineOdd

open HadamardModular
open scoped BigOperators

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem four_dvd (n : ℕ) (hn : 4 ∣ n) : HasMH 9 n := by
  obtain ⟨H, hs, hg⟩ := HadamardModThirtySix.integer_matrix n hn
  exact (hasMH_iff_integer 9 n).mpr ⟨H, hs, fun i j => (hg i j).of_dvd (by decide)⟩

/-- A regular square changes the order by 63 in the class one modulo nine. -/
theorem one_step {n : ℕ} (hn : n % 9 = 1) (h : HasMH 9 n) : HasMH 9 (n+63) := by
  cases n with
  | zero => contradiction
  | succ n =>
    let H := HadamardRegularSquare.paleyMatrix (ZMod 7)
    have e (i j) := HadamardRegularSquare.paleyMatrix_gram (ZMod 7)
      (by rw [ZMod.ringChar_zmod_n]; decide) (by simp) i j
    have hn' : (n : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr (by omega)
    have step := regular_square_step H (HadamardRegularSquare.paleyMatrix_sign _) e
      (show (Fintype.card (Option (ZMod 7)) : ZMod 9) = -1 by simp; decide) h hn'
    simpa using step


open HadamardMaskCheck HadamardMaskOrbit HadamardGoethalsSeidel

-- The five multiplication-by-nine orbits start at 2, 3, 5, 29 and 31.
private def word : ℕ := 0x1299602006a0539ea40894497144c1184842a82c2158015617042b3402e2e0296082440c11a8842d8a8210928d714246a2511a0a00d64077c5c00ac146f08803102914060441a139e0e10044a56e5811ac10068b02399094d1004292139e2c08520a62c1009a094c31a823512353000045053922680d64236c4c0088b46c0382718019b1804030429c0e08d0486605c412c84eb0b8204931dc1704402133c2208120a1ec1c112c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem autocorrelations (s : Fin 1333) (hs : s ≠ 0) :
    corr (maskWord word) (maskWord word) s = (3 : ZMod 9) := by
  have h := four_autocorr_of_cover (n:=1333) 9 word word word word 9 1185
    [(1, 105), (2, 105), (3, 105), (5, 105), (6, 105), (7, 105), (10, 105), (11, 105), (14, 105), (15, 105), (22, 105), (29, 105), (31, 21), (43, 15), (62, 21), (129, 15)] 12
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s hs
  let a := autocorr 1333 word s.val
  have hh : (4*a : ℤ) ≡ 12 [ZMOD 9] := by
    change (4*a : ℤ) % 9 = 12 % 9
    norm_num at h ⊢
    simpa only [show 4*a=a+a+a+a by ring, a] using h
  have zz : (4 : ZMod 9) * (a : ZMod 9) = 12 := by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 9).mpr hh
  have : (a : ZMod 9) = 7 * (4*(a:ZMod 9)) := by rw [← mul_assoc, show (7:ZMod 9)*4=1 by decide, one_mul]
  rw [zz] at this
  exact (corr_eq_score word s).trans (this.trans (by decide))

/-- An explicit modular design supplies increment 1332 at every order seven modulo nine. -/
theorem seven_step {n : ℕ} (hn : n % 9 = 7) (h : HasMH 9 n) : HasMH 9 (n+1332) := by
  cases n with
  | zero => contradiction
  | succ n =>
    let w : Fin 1333 → ZMod 9 := maskWord word
    let S (i j : Fin 1333) := w (j+i)
    have hs : SignMatrix S := by
      intro i j
      cases hh : word.testBit (j+i).val <;> simp [S,w,maskWord,hh]
    have hsum : ∑ t, w t = 1 := by
      have h0 : (score 1333 word 0 : ZMod 9) = 1 := by decide +kernel
      simpa [w,maskWord,h0] using dot_eq_score 9 1333 word 0
    have hr (i) : ∑ t, S i t = 1 :=
      (Equiv.sum_comp (Equiv.addRight i) w).trans hsum
    have hpair (i j : Fin 1333) (hij : i≠j) : ∑ t, S i t * S j t = -(n:ZMod 9) := by
      have hn' : (n : ZMod 9) = 6 :=
        (ZMod.natCast_eq_natCast_iff _ 6 9).mpr (show n%9=6 by omega)
      have e := Equiv.sum_comp (Equiv.addRight i) (fun t => w t * w (t+(j-i)))
      change (∑ t, w (t+i)*w ((t+i)+(j-i))) = corr w w (j-i) at e
      have arg (t : Fin 1333) : (t+i)+(j-i)=t+j := by abel
      calc
        _ = corr w w (j-i) := by simpa only [S,arg] using e
        _ = 3 := autocorrelations _ (sub_ne_zero.mpr hij.symm)
        _ = -(n:ZMod 9) := by rw [hn']; decide
    have step := extend_sign h S hs hr hpair (by rw [Fintype.card_fin]; decide)
    rw [Fintype.card_fin] at step
    exact (congrArg (HasMH 9) (show n+1333=(n+1)+1332 by omega)).mp step

/-- Descend by at most twelve steps until reaching a product of two orders
equal to four modulo nine. Both factors have the elementary sign matrix. -/
theorem seven_all {n : ℕ} (hn : n%9=7) (large : 15984≤n) : HasMH 9 n := by
  let t := (11*n)%13
  let u := (n-1332*t)/13
  have hdiv : n = 13*u + 1332*t := by dsimp [u,t]; omega
  have hu : u%9=4 := by omega
  have seed : HasMH 9 (13*u) := tensor (base_four 13 (by decide))
    (base_four u ((ZMod.natCast_eq_natCast_iff _ 4 9).mpr hu))
  have lift (k : ℕ) : HasMH 9 (13*u + 1332*k) := by
    induction k with
    | zero => simpa using seed
    | succ k ih =>
      have e := seven_step (n:=13*u+1332*k) (by omega) ih
      simpa only [Nat.mul_succ, Nat.add_assoc] using e
  exact hdiv ▸ lift t

/-- All orders in the class one modulo nine are covered after 189. -/
theorem one_all {n : ℕ} (hn : n%9=1) (hl : 189≤n) : HasMH 9 n := by
  let t := (3*n)%4
  let u := n-63*t
  have hsum : n=u+63*t := by dsimp [u,t]; omega
  have h4 : 4 ∣ u := by dsimp [u,t]; omega
  have h9 : u%9=1 := by omega
  have lift (k : ℕ) : HasMH 9 (u+63*k) := by
    induction k with
    | zero => simpa using four_dvd u h4
    | succ k ih =>
      have e := one_step (n:=u+63*k) (by omega) ih
      simpa only [Nat.mul_succ,Nat.add_assoc] using e
  exact hsum ▸ lift t

theorem large_unit_square {n : ℕ} (hr : n%9=1 ∨ n%9=7) (h : 15984≤n) : HasMH 9 n := by
  rcases hr with hr|hr
  · exact one_all hr (by omega)
  · exact seven_all hr h

#print axioms one_step
#print axioms seven_step
#print axioms large_unit_square

end HadamardModNineOdd
