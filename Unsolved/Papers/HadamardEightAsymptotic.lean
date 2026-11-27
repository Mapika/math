import Unsolved.Papers.HadamardHalfProduct
import Unsolved.Papers.HadamardWeighingProgressions

/-!
# All sufficiently large eight-divisible orders at every positive modulus

Agayan's ordinary half-product, applied to two Paley factors, gives
arbitrarily large ordinary starters in every progression of eighth-orders.
The weighing-minor increment turns those starters into modular tails.
-/

namespace HadamardEightAsymptotic
open HadamardModular

/-- The eighth-order parameter can be prescribed modulo any period. -/
theorem ordinary_starters {D : ℕ} (hD : 0<D) (z bound : ℕ) :
    ∃ k : ℕ, bound<k ∧ k≡z [MOD D] ∧ HasMH 0 (8*k) := by
  obtain ⟨b,a,hb,ha,hr,_,HB,HA⟩ := HadamardSixteenSeeds.two_factors hD z bound
  have product := HadamardHalfProduct.half_product (a:=2*b) (b:=2*a)
    ((show 2*(2*b)=4*b by ring) ▸ HB) ((show 2*(2*a)=4*a by ring) ▸ HA)
  exact ⟨b*a,hb.trans_le (Nat.le_mul_of_pos_right b ha),hr,(show 2*(2*b)*(2*a)=8*(b*a) by ring) ▸ product⟩

/-- Every sufficiently large multiple of eight occurs at the fixed modulus. -/
theorem all_large {M : ℕ} (hm : 0<M) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → 8∣n → HasMH M n := by
  obtain ⟨B,hB⟩ := HadamardSemigroup.finite_class_threshold
    (P:=fun k => HasMH M (8*k)) (m:=2*M) (by positivity) (fun _ => True) (by
      intro r _
      exact HadamardWeighingProgressions.class_tail hm (c:=2) (by decide) r.val
        (fun d z _ bound => ordinary_starters (by positivity) z bound))
  refine ⟨8*B,fun n hn hd => ?_⟩
  obtain ⟨k,rfl⟩ := hd
  exact hB k (by omega) trivial

theorem integer_matrices {M : ℕ} (hm : 0<M) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → 8∣n →
      ∃ H : Matrix (Fin n) (Fin n) ℤ, (∀ i j,H i j=1 ∨ H i j= -1) ∧
        ∀ i j,(H*H.transpose) i j ≡ (if i=j then (n:ℤ) else 0) [ZMOD M] := by
  simpa only [hasMH_iff_integer] using all_large hm

/-- To reach all multiples of four it now suffices to fill refinements
of odd quarter-orders with ordinary starters. -/
theorem four_of_odd_starters {M : ℕ} (hm : 0<M)
    (seeds : ∀ d z : ℕ, Odd z → ∀ bound : ℕ,
      ∃ k : ℕ, bound<k ∧ k≡z [MOD 2^d*(2*M)] ∧ HasMH 0 (4*k)) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → 4∣n → HasMH M n := by
  have two (k r : ℕ) (hr : k≡r [MOD 2*M]) : k%2=r%2 := hr.of_mul_right M
  obtain ⟨B,hB⟩ := HadamardSemigroup.finite_class_threshold
    (P:=fun k => HasMH M (4*k)) (m:=2*M) (by positivity) (fun r => Odd r.val) (by
      intro r odd
      simpa only [Nat.mul_one] using HadamardWeighingProgressions.class_tail hm
        (c:=1) (by decide) r.val (fun d z zr bound =>
          seeds d z (Nat.odd_iff.mpr ((two z r.val zr).trans (Nat.odd_iff.mp odd))) bound))
  obtain ⟨E,hE⟩ := all_large hm
  refine ⟨max (4*B) E,fun n hn hd => ?_⟩
  by_cases eight : 8∣n
  · exact hE n (by omega) eight
  obtain ⟨k,rfl⟩ := hd
  apply hB k (by omega)
  exact Nat.odd_iff.mpr ((two k (k%(2*M)) (Nat.mod_modEq k _).symm).symm.trans (by omega))

#print axioms ordinary_starters
#print axioms all_large
#print axioms integer_matrices
#print axioms four_of_odd_starters
end HadamardEightAsymptotic
