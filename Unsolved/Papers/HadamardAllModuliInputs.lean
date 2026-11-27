import Unsolved.Papers.HadamardAllModuli
import Unsolved.Papers.HadamardPaleyFourBlocks
import Unsolved.Papers.HadamardXiaTMatrix
import Unsolved.Papers.HadamardMod128

/-!
# The finite-field inputs to the asymptotic modular Hadamard theorem

The square-order supplementary difference sets are Theorem 6 of Xia, Xia,
Seberry and Zuo, together with the even point multiplicities used before their
Theorem 7. A basis identifies the additive group of the quadratic field with
two copies of the prime field. Both four-block Paley constructions and their
product with the T-functions are formalized. See `docs/all-moduli.md`.

Kline’s Theorems F–H (21 November 2026) give special moduli and
progressions, including a modulus-dependent power of two for every
modulus. The present uniform divisor-four result uses the published
finite-field input below.
https://doi.org/10.5281/zenodo.24421216
-/

namespace HadamardAllModuli
open HadamardModular HadamardAbelianProduct

/-- The published supplementary difference sets, in additive field coordinates. -/
def XiaDifferenceSets : Prop := ∀ (q : ℕ) [Fact q.Prime], q%8=3 →
  ∃ D : Fin 4 → Finset (ZMod q × ZMod q),
    (∀ i, (D i).card=q*((q-1)/2)) ∧
    (∀ x, Even ((Finset.univ : Finset (Fin 4)).filter (fun i => x∈D i)).card) ∧
    ∀ s, s≠0 → ∑ i, (Finset.univ.filter (fun x => x∈D i ∧ x+s∈D i)).card=q*(q-2)

/-- The Walsh transform and the abelian product build the ordinary starters. -/
theorem squarePaleyOrders_of_xia (xia : XiaDifferenceSets) :
    SquarePaleyOrders := by
  intro q p e b hq qmod hp he hb hpb
  let : Fact q.Prime := ⟨hq⟩
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero b := ⟨by obtain ⟨k,hk⟩ := hb; omega⟩
  obtain ⟨D,hk,even,dif⟩ := xia q qmod
  have card : Fintype.card (ZMod q × ZMod q)=q^2 := by
    simp [pow_two]
  obtain ⟨t,sign,corr⟩ := HadamardXiaTMatrix.of_xia_counts qmod card D hk even dif
  obtain ⟨h,H⟩ := HadamardPaleyFourBlocks.of_prime he hb hpb
  simpa only [card,ZMod.card,Nat.mul_assoc] using construct t sign corr h H

/-- Ordinary Hadamard quarter-orders are cofinal in every arithmetic progression. -/
theorem ordinary_progression_of_xia (xia : XiaDifferenceSets) {D : ℕ} (hd : 0<D)
    (r bound : ℕ) : ∃ k : ℕ, bound<k ∧ k≡r [MOD D] ∧ HasMH 0 (4*k) :=
  ordinary_progression (squarePaleyOrders_of_xia xia) hd r bound

/-- Every sufficiently large multiple of four occurs at the fixed modulus. -/
theorem integer_matrices_of_xia (xia : XiaDifferenceSets)
    {M : ℕ} (hm : 0<M) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → 4∣n →
      ∃ H : Matrix (Fin n) (Fin n) ℤ, (∀ i j,H i j=1 ∨ H i j= -1) ∧
        ∀ i j,(H*H.transpose) i j ≡ (if i=j then (n:ℤ) else 0) [ZMOD M] :=
  integer_matrices (squarePaleyOrders_of_xia xia) hm

/-- At a positive modulus divisible by four the tail has exactly those orders. -/
theorem eventual_iff_of_xia (xia : XiaDifferenceSets)
    {M : ℕ} (hm : 0<M) (four : 4∣M) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH M n ↔ 4∣n) := by
  obtain ⟨B,hB⟩ := integer_matrices_of_xia xia hm
  exact ⟨max B 3,fun n hn =>
    ⟨HadamardMod128.four_dvd_of_three_rows four (by omega),
     fun h => (hasMH_iff_integer M n).mpr (hB n (by omega) h)⟩⟩

#print axioms squarePaleyOrders_of_xia
#print axioms ordinary_progression_of_xia
#print axioms integer_matrices_of_xia
#print axioms eventual_iff_of_xia
end HadamardAllModuli
