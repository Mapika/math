import Unsolved.Papers.HadamardMod36PairSeeds
import Unsolved.Papers.HadamardProjectiveDesign
import Unsolved.Papers.HadamardSmallSkew
import Unsolved.Papers.HadamardTensorScale
import Unsolved.Papers.HadamardMaskCheck
import Unsolved.Papers.HadamardPaleyTwo
import Mathlib.FieldTheory.Finite.GaloisField

/-!
STATUS: NEW (finite range only — Jeffery Kline's Theorem F, 21 November 2026,
gives every sufficiently large multiple of four at each modulus 4p^a, which
includes 36; https://doi.org/10.5281/zenodo.24421216. The theorem below also covers the orders
below his threshold.)

# Exact existence at modulus 36

The cyclic character-block extensions cover five residues of the quarter-order.
For the residue seven modulo nine, the plane PG(2,8) first extends an
18-modular matrix at half the desired order. Tensoring with an ordinary
order-two matrix then doubles both its order and the modulus.
-/

namespace HadamardModThirtySix
set_option maxRecDepth 8000
open HadamardModular HadamardRealCoreExtension
open scoped BigOperators

private theorem of_skew {m n : ℕ} (h : HasSkewHadamard n) : HasMH m n := by
  obtain ⟨H,h⟩ := h
  refine ⟨fun i j => (H i j : ZMod m), ?_, ?_⟩
  · intro i j; rcases h.sign i j with he|he <;> simp [he]
  · intro i j hij; simp only [← Int.cast_mul, ← Int.cast_sum,h.orthogonal i j hij,Int.cast_zero]

private theorem small {m n : ℕ} (hn : 0<n) (h4 : 4∣n) (hmax : n≤128) : HasMH m n :=
  of_skew (HadamardSmallSkew.exists_of_four_dvd n hn h4 hmax)

open HadamardProjectiveDesign in
open scoped HadamardProjectiveDesign in
/-- The signed plane of order eight has 73 points, row sum 55 and
distinct-row inner product 41. It extends orders 14 modulo 18 by 72. -/
theorem plane_step {n : ℕ} (hn : n%18=13) (h : HasMH 18 (n+1)) : HasMH 18 (n+73) := by
  classical
  let F := GaloisField 2 3
  let : Fintype F := Fintype.ofFinite F
  have h8 : Fintype.card F=8 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 3 (by decide)
  have h73 : Fintype.card (Points F 2)=73 := by
    rw [point_count,h8]; decide
  let D := incidence F 2 (ZMod 18)
  obtain ⟨hbits, hrow, _, hpair⟩ := incidence_counts (F:=F) (d:=2) (ZMod 18)
  change ∀ i, ∑ t, D i t = _ at hrow
  change ∀ i j, i≠j → ∑ t, D i t * D j t = _ at hpair
  rw [h8] at hrow hpair
  have hr (i) : ∑ t, D i t=9 := hrow i
  have hp (i j) (hij : i≠j) : ∑ t, D i t * D j t=1 := hpair i j hij
  let S := HadamardConferenceBlock.signed D
  have hs (i j) : S i j = 1 ∨ S i j = -1 := by
    rcases hbits i j with he|he <;> change D i j = _ at he <;>
      norm_num [S,HadamardConferenceBlock.signed,he]
  have hsr (i) : ∑ t, S i t=1 := by
    simp only [S,HadamardConferenceBlock.signed,Finset.sum_sub_distrib, ← Finset.mul_sum,hr,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul,mul_one,h73]
    decide
  have hn' : (n:ZMod 18)=13 := (ZMod.natCast_eq_natCast_iff n 13 18).mpr hn
  have hsp (i j) (hij : i≠j) : ∑ t, S i t*S j t = -(n:ZMod 18) := by
    have point (t) : S i t*S j t =
        4*(D i t*D j t) - 2*D i t - 2*D j t + 1 := by
      dsimp [S,HadamardConferenceBlock.signed]; ring
    simp only [point,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      hp i j hij,hr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,h73,hn']
    decide
  simpa only [h73] using extend_sign h S hs hsr hsp (by rw [h73]; decide)

/-- All half orders in the class seven modulo nine from 32 onward. -/
theorem half_order {k : ℕ} (hr : k%9=7) (hk : 16≤k) : HasMH 18 (2*k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hl : k<52
    · have alt : k=16 ∨ k=25 ∨ k=34 ∨ k=43 := by omega
      rcases alt with h|h|h|h <;> subst k
      · exact small (by decide) (by decide) (by decide)
      · exact HadamardMod36PairSeeds.order50
      · exact small (by decide) (by decide) (by decide)
      · exact HadamardMod36PairSeeds.order86
    · let j := 2*(k-36)-1
      have hj : j+1=2*(k-36) := by dsimp [j]; omega
      have H : HasMH 18 (j+1) := hj ▸ ih (k-36) (by omega) (by omega) (by omega)
      have P := plane_step (n:=j) (by dsimp [j]; omega) H
      convert P using 1; dsimp [j]; omega

/-- One of the five prime-product extension steps, stated on quarter-orders. -/
private theorem advance {p q d k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp4 : p%4=3) (hq4 : q%4=3) (hpq : p*q=4*d+1)
    (hd : 9∣d) (hdk : d<k) (hr : (4*k)%36=(q+1)%36)
    (H : HasMH 36 (4*(k-d))) : HasMH 36 (4*k) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let j := 4*(k-d)-1
  have hj : j+1=4*(k-d) := by dsimp [j]; omega
  have hpq' : (p:ZMod 36)*q=1 := by
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff (p*q) 1 36).mpr (by change (p*q)%36=1; omega)
  have hr' : (j:ZMod 36)=q := by
    apply (ZMod.natCast_eq_natCast_iff ..).mpr; change j%36=q%36; dsimp [j]; omega
  have hh := prime_character_step 36 p q hp4 hq4 hpq' (hj ▸ H) hr'
  convert hh using 1; dsimp [j]; omega

private theorem paleyPrime (p : ℕ) (hp : p.Prime) (h4 : p%4=3) : HasMH 36 (p+1) := by
  let : Fact p.Prime := ⟨hp⟩
  exact paley p h4

private theorem order344 : HasMH 36 344 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let F := GaloisField 7 3
  let : Fintype F := Fintype.ofFinite F
  have hF : Fintype.card F=343 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 7 3 (by decide)
  apply of_skew
  simpa [hF] using paley_skew F (by rw [ringChar.eq F 7]; decide) (by rw [hF])

private theorem order204 : HasMH 36 204 := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  exact HadamardPaleyTwo.prime_power 101 1 (by decide) (by decide) (by decide)

set_option maxRecDepth 8000 in
private theorem order236 : HasMH 36 236 :=
  HadamardMaskCheck.of_masks (n:=59) 1 1 0x5d49de7c1846d44 0x5d49de7c1846d44 (by decide +kernel)

private theorem initial {k : ℕ} (hk : 0<k)
    (hr : (k%9=2 ∨ k%9=8) ∧ k≤54 ∨ (k%9=3 ∨ k%9=6) ∧ k≤63 ∨ k%9=5 ∧ k≤90) :
    HasMH 36 (4*k) := by
  by_cases hsmall : k≤32
  · exact small (by omega) (by omega) (by omega)
  · have alt : k=33 ∨ k=35 ∨ k=38 ∨ k=39 ∨ k=41 ∨ k=42 ∨ k=44 ∨ k=47 ∨
        k=48 ∨ k=50 ∨ k=51 ∨ k=53 ∨ k=57 ∨ k=59 ∨ k=60 ∨ k=68 ∨ k=77 ∨ k=86 := by omega
    rcases alt with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k
    · exact paleyPrime 131 (by decide) (by decide)
    · exact paleyPrime 139 (by decide) (by decide)
    · exact paleyPrime 151 (by decide) (by decide)
    · exact HadamardMaskCheck.of_masks (n:=39) 1 1 1 0 (by decide +kernel)
    · exact paleyPrime 163 (by decide) (by decide)
    · exact paleyPrime 167 (by decide) (by decide)
    · exact tensor (small (n:=4) (by decide) (by decide) (by decide))
        (small (n:=44) (by decide) (by decide) (by decide))
    · exact HadamardMaskCheck.of_masks (n:=47) 1 1 0 0 (by decide +kernel)
    · exact paleyPrime 191 (by decide) (by decide)
    · exact paleyPrime 199 (by decide) (by decide)
    · exact order204
    · exact paleyPrime 211 (by decide) (by decide)
    · exact paleyPrime 227 (by decide) (by decide)
    · exact order236
    · exact paleyPrime 239 (by decide) (by decide)
    · exact paleyPrime 271 (by decide) (by decide)
    · exact paleyPrime 307 (by decide) (by decide)
    · exact order344

#print axioms plane_step

/-- A 36-modular Hadamard matrix exists at every order divisible by four. -/
theorem all_multiples_of_four (n : ℕ) (hn : 4∣n) : HasMH 36 n := by
  obtain ⟨k,rfl⟩ := hn
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k=0
    · subst k; exact base_zero _ (by decide)
    by_cases hi : (k%9=2 ∨ k%9=8) ∧ k≤54 ∨ (k%9=3 ∨ k%9=6) ∧ k≤63 ∨ k%9=5 ∧ k≤90
    · exact initial (by omega) hi
    have takeStep (p q d : ℕ) (hp : p.Prime) (hq : q.Prime)
        (hp4 : p%4=3) (hq4 : q%4=3) (hpq : p*q=4*d+1)
        (hd : 9∣d) (hpos : 0<d) (hdk : d<k) (hr : (4*k)%36=(q+1)%36) :
        HasMH 36 (4*k) := advance hp hq hp4 hq4 hpq hd hdk hr (ih _ (by omega))
    have alt : k%9=0 ∨ k%9=1 ∨ k%9=2 ∨ k%9=3 ∨ k%9=4 ∨ k%9=5 ∨ k%9=6 ∨ k%9=7 ∨ k%9=8 := by omega
    rcases alt with h|h|h|h|h|h|h|h|h
    · apply base_zero; apply (ZMod.natCast_eq_zero_iff ..).mpr; omega
    · apply base_four; exact (ZMod.natCast_eq_natCast_iff _ 4 _).mpr (by change (4*k)%36=4; omega)
    · exact takeStep 31 7 54 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by omega) (by omega)
    · exact takeStep 23 11 63 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by omega) (by omega)
    · exact binary_lift (base_four k ((ZMod.natCast_eq_natCast_iff k 4 9).mpr h)) 2
    · exact takeStep 19 19 90 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by omega) (by omega)
    · exact takeStep 11 23 63 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by omega) (by omega)
    · by_cases low : k<16
      · have hk : k=7 := by omega
        subst k; exact small (by decide) (by decide) (by decide)
      · convert binary_lift (half_order h (by omega)) 1 using 1 <;> omega
    · exact takeStep 7 31 54 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by omega) (by omega)

/-- An actual integer sign matrix with all off-diagonal row products
divisible by 36, and with exact row norm squared n. -/
theorem integer_matrix (n : ℕ) (hn : 4∣n) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, (∀ i j, H i j=1 ∨ H i j= -1) ∧
      ∀ i j, (H*H.transpose) i j ≡ (if i=j then (n:ℤ) else 0) [ZMOD 36] :=
  (hasMH_iff_integer 36 n).mp (all_multiples_of_four n hn)

#print axioms all_multiples_of_four
#print axioms integer_matrix

end HadamardModThirtySix
