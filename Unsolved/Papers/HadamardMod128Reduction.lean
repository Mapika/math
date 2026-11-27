import Unsolved.Papers.HadamardMod128CensusJoined
import Unsolved.Papers.HadamardMod128Census
import Unsolved.Papers.HadamardMod128ProductJoined
import Unsolved.Papers.HadamardMod128ProductSeed
import Unsolved.Papers.HadamardMod128BorderedSeeds
import Unsolved.Papers.HadamardMod128OrbitSeeds
import Unsolved.Papers.HadamardMod128CyclicSeeds
import Unsolved.Papers.HadamardMod128JoinedSeeds
import Unsolved.Papers.HadamardSmallSkew
import Unsolved.Papers.HadamardUnequalCores
import Unsolved.Papers.HadamardModularSeeds
import Unsolved.Papers.HadamardPaleyTwo
import Unsolved.Papers.HadamardPaleyQuadruple

/-!
# All orders at modulus 128 from an explicit finite list

The ordinary input orders are covered by Egan et al., Table 5, and its November
2026 update. The imported certificate modules encode the modular witnesses as sign arrays. The reduction uses Paley constructions,
doubling and skew conference matrices. Each odd quarter-order residue has
its own threshold for the induction. See `docs/proofs.md`.
-/

namespace HadamardMod128Reduction
open HadamardModular HadamardRealCoreExtension

/-- Base orders covered by the published ordinary census. -/
private def candidateOrders : List ℕ := [
  156, 236, 292, 324, 356, 372, 404, 412, 436, 452, 476,
  508, 596, 604, 612, 716, 732, 756, 764, 836, 852, 876, 892, 956, 964, 980,
  988, 996, 1004, 1012, 1076, 1100, 1108, 1132, 1148, 1212, 1220, 1244, 1268, 1276, 1340,
  1364, 1380, 1388, 1396, 1476, 1492, 1508, 1588, 1604, 1612, 1636, 1652, 1732, 1740, 1772,
  1780, 1844, 1852, 1892, 1900, 1916, 1972, 2036, 2108, 2116, 2148, 2156, 2164, 2172, 2228,
  2276, 2284, 2292, 2300, 2356, 2380, 2420, 2484, 2492, 2508, 2516, 2524, 2548, 2612, 2620,
  2628, 2636, 2652, 2668, 2756, 2772, 2780, 2788, 2796, 2812, 2884, 2892, 2900, 2916, 2924,
  2932, 2996, 3028, 3036, 3044, 3052, 3060, 3124, 3132, 3140, 3148, 3156, 3172, 3180, 3268,
  3284, 3292, 3380, 3404, 3412, 3428, 3436, 3516, 3524, 3532, 3564, 3636, 3652, 3668, 3676,
  3684, 3708, 3764, 3772, 3796, 3812, 3820, 3836, 3892, 3916, 3940, 3956, 3964, 4044, 4068,
  4084, 4148, 4172, 4188, 4196, 4204, 4292, 4300, 4316, 4332, 4404, 4436, 4468, 4532, 4556,
  4572, 4580, 4660, 4700, 4708, 4732, 4796, 4812, 4820, 4828, 4844, 4852, 4860, 4916, 4924,
  4940, 4964, 4972, 4980, 5068, 5076, 5084, 5092, 5196, 5204, 5212, 5300, 5332, 5340, 5364,
  5372, 5436, 5452, 5476, 5492, 5572, 5588, 5612, 5628, 5700, 5732, 5740, 5812, 5860, 5876,
  5956, 5964, 5972, 5980, 6108, 6116, 6140, 6196, 6228, 6260, 6348, 6356, 6372, 6388, 6468,
  6484, 6500, 6588, 6596, 6612, 6636, 6644, 6716, 6732, 6740, 6756, 6772, 6892, 6980, 6996,
  7004, 7012, 7108, 7124, 7140, 7252, 7260, 7268, 7372, 7380]

private def alternatives : List ℕ := HadamardMod128Census.orders ++ HadamardMod128CensusJoined.orders

private theorem alternative (n : ℕ) (hn : n ∈ alternatives) : HasMH 128 n := by
  rcases List.mem_append.mp hn with left|right
  · exact HadamardMod128Census.certified n left
  · exact HadamardMod128CensusJoined.certified n right

/-- Published ordinary witnesses used in the final theorem. An order drops out
as soon as the verified modular array catalogue supplies an alternative. -/
def ordinaryOrders : List ℕ :=
  candidateOrders.filter (fun n => decide (n ∉ alternatives))

/-- Number of ordinary matrices in the two-catalogue reduction. -/
theorem ordinary_input_count : ordinaryOrders.length = 64 := by decide +kernel

/-- The intersection with the ten November additions to the ordinary census. -/
theorem november_inputs :
    ordinaryOrders.filter (fun n => ([2572, 3356, 3436, 3820, 4204, 5912, 6712,
      6796, 8248, 8696] : List ℕ).contains n) = [3436] := by decide +kernel

/-- Size of a skew conference matrix in the sixteen odd quarter-order residues. -/
private def outer (s : ℕ) : ℕ := (#[44, 36, 28, 20, 12, 4, 124, 116, 108, 100, 92, 84, 76, 68, 60, 52] : Array ℕ)[s/8]?.getD 0

private def period (s : ℕ) : ℕ := (outer s-1)*(s-1)-1

private theorem residue_data (s : ℕ) (hs : s<128) (ho : s%8=4) :
    let b := outer s
    4 ≤ b ∧ b ≤ 128 ∧ 4 ∣ b ∧ 0 < period s ∧ period s < 7553 ∧
    128 ∣ period s ∧ ((b-1)*(s-1))%128=1 ∧ s ≤ period s := by
  have good : ∀ j : Fin 128, j.val%8=4 →
      4 ≤ outer j.val ∧ outer j.val ≤ 128 ∧ 4 ∣ outer j.val ∧ 0 < period j.val ∧
      period j.val < 7553 ∧ 128 ∣ period j.val ∧
      ((outer j.val-1)*(j.val-1))%128=1 ∧ j.val ≤ period j.val := by
    decide +kernel
  exact good ⟨s,hs⟩ ho

private def exponent : ℕ → ℕ
  | 25 => 2
  | 27 => 3
  | 49 => 2
  | 169 => 2
  | 243 => 5
  | 289 => 2
  | 343 => 3
  | 361 => 2
  | 625 => 4
  | 1331 => 3
  | 1369 => 2
  | 1849 => 2
  | 2209 => 2
  | 2401 => 4
  | 2809 => 2
  | 3125 => 5
  | 6859 => 3
  | _ => 1

private def fieldOK (q : ℕ) : Prop := 2 < q ∧ q.minFac^(exponent q)=q
private instance (q : ℕ) : Decidable (fieldOK q) := inferInstanceAs (Decidable (_ ∧ _))

private def certifiedOrders : List ℕ := [
  268, 2676, 2876, 3004, 3452, 3788, 4076, 4156, 4348, 4412, 4460, 4676, 5692, 5708,
  5748, 5756, 5884, 5948, 5996, 6236, 6268, 6476, 6852, 6876, 6988, 7132, 7148, 7388]

private theorem certified (n : ℕ) (h : n ∈ certifiedOrders) : HasMH 128 n := by
  simp only [certifiedOrders, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact HadamardMaskCheck.of_masks (m:=128) (n:=67) 1 1 1 0 (by decide +kernel)
  · exact HadamardMod128CyclicSeeds.order2676
  · exact HadamardMod128JoinedSeeds.order2876
  · exact HadamardMod128CyclicSeeds.order3004
  · exact HadamardMod128JoinedSeeds.order3452
  · exact HadamardMod128BorderedSeeds.order3788
  · exact HadamardMod128JoinedSeeds.order4076
  · exact HadamardMod128BorderedSeeds.order4156
  · exact HadamardMod128ProductJoined.order4348
  · exact HadamardMod128JoinedSeeds.order4412
  · exact HadamardMod128BorderedSeeds.order4460
  · exact HadamardMod128OrbitSeeds.order4676
  · exact HadamardMod128OrbitSeeds.order5692
  · exact HadamardMod128JoinedSeeds.order5708
  · exact HadamardMod128OrbitSeeds.order5748
  · exact HadamardMod128JoinedSeeds.order5756
  · exact HadamardMod128OrbitSeeds.order5884
  · exact HadamardMod128JoinedSeeds.order5948
  · exact HadamardMod128BorderedSeeds.order5996
  · exact HadamardMod128JoinedSeeds.order6236
  · exact HadamardMod128ProductJoined.order6268
  · exact HadamardMod128JoinedSeeds.order6476
  · exact HadamardMod128OrbitSeeds.order6852
  · exact HadamardMod128ProductSeed.order6876
  · exact HadamardMod128OrbitSeeds.order6988
  · exact HadamardMod128JoinedSeeds.order7132
  · exact HadamardMod128JoinedSeeds.order7148
  · exact HadamardMod128JoinedSeeds.order7388

private def hasBase (n : ℕ) : Prop :=
  n ≤ 128 ∨ n ∈ candidateOrders ∨ n ∈ certifiedOrders ∨ fieldOK (n-1) ∨ fieldOK (n/2-1) ∨
    (fieldOK (n/4) ∧ n/4%4=3 ∧ ((3*(n/4))%128=5 ∨ (3*(n/4))%128=13))
private instance (n : ℕ) : Decidable (hasBase n) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem baseCatalogue :
    (List.range 944).all (fun k => decide (let n := 8*k+4
      n%128 ≠ 4 → n ≤ period (n%128) → hasBase n)) = true := by
  decide +kernel

private theorem reduce_integer {n : ℕ} (h : HasMH 0 n) : HasMH 128 n := by
  obtain ⟨H, hs, hg⟩ := (hasMH_iff_integer 0 n).mp h
  apply (hasMH_iff_integer 128 n).mpr
  refine ⟨H, hs, fun i j => ?_⟩
  have eq := hg i j
  rw [show (↑(0:ℕ):ℤ)=0 by rfl, Int.modEq_zero_iff] at eq
  rw [eq]

private theorem reduce_skew {n : ℕ} (h : HasSkewHadamard n) : HasMH 128 n := by
  obtain ⟨M, hM⟩ := h
  refine ⟨fun i j => (M i j : ZMod 128), ?_, ?_⟩
  · intro i j
    rcases hM.sign i j with e|e <;> simp [e]
  · intro i j he
    simp only [← Int.cast_mul, ← Int.cast_sum, hM.orthogonal i j he, Int.cast_zero]

private theorem field_seed {q : ℕ} (h : fieldOK q) (ho : q%2=1) :
    (q%4=3 → HasMH 128 (q+1)) ∧
    (q%4=1 → HasMH 128 (2*(q+1))) ∧
    (q%4=3 → ((3*q)%128=5 ∨ (3*q)%128=13) → HasMH 128 (4*q)) := by
  classical
  have hq := h.1
  have h2 : q.minFac ≠ 2 := by
    intro e
    have := Nat.minFac_dvd q
    rw [e, Nat.dvd_iff_mod_eq_zero] at this
    omega
  have : Fact q.minFac.Prime := ⟨Nat.minFac_prime (by omega)⟩
  have hk : exponent q ≠ 0 := by
    intro e
    have := h.2
    rw [e,pow_zero] at this
    omega
  let F := GaloisField q.minFac (exponent q)
  let : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F=q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card q.minFac (exponent q) hk, h.2]
  have charF : ringChar F ≠ 2 := by rwa [ringChar.eq F q.minFac]
  refine ⟨fun h4 => ?_, fun h4 => ?_, fun h4 hmod => ?_⟩
  · apply reduce_skew
    simpa [hc] using paley_skew F charF (by simpa [hc] using h4)
  · simpa [hc] using HadamardPaleyTwo.of_field (m:=128) F charF (by simpa [hc] using h4)
  · rcases hmod with h5|h13
    · have zz := (ZMod.natCast_eq_natCast_iff (3*q) 5 128).mpr h5
      simpa [hc] using HadamardPaleyQuadruple.of_field (m:=128) (F:=F) charF
        (by simpa [hc] using h4) (by rw [hc]; push_cast at zz; linear_combination zz)
    · have zz := (ZMod.natCast_eq_natCast_iff (3*q) 13 128).mpr h13
      simpa [hc] using HadamardPaleyQuadruple.of_field_singletons (m:=128) (F:=F) true charF
        (by simpa [hc] using h4) (by rw [hc]; push_cast at zz; simp only [↓reduceIte]; linear_combination zz)

private theorem base_case {n : ℕ} (h : hasBase n) (ho : n%8=4)
    (modular : ∀ s ∈ ordinaryOrders, HasMH 128 s) : HasMH 128 n := by
  rcases h with h|h|h|h|h|⟨h,q4,qmod⟩
  · exact reduce_skew (HadamardSmallSkew.exists_of_four_dvd n (by omega) (by omega) h)
  · by_cases provided : n ∈ alternatives
    · exact alternative n provided
    · exact modular n (by simp [ordinaryOrders, h, provided])
  · exact certified n h
  · obtain ⟨hp,_,_⟩ := field_seed h (by omega)
    simpa [show n-1+1=n by omega] using hp (by omega)
  · obtain ⟨_,hp,_⟩ := field_seed h (by omega)
    simpa [show 2*(n/2-1+1)=n by omega] using hp (by omega)
  · obtain ⟨_,_,hp⟩ := field_seed h (by omega)
    simpa [show 4*(n/4)=n by omega] using hp q4 qmod

private theorem one_small_size {t r a : ℕ} (outerMatrix : HasSkewHadamard (t+1))
    (large : HasMH 128 (a+1)) (small : HasMH 128 (r+1))
    (ha : (a:ZMod 128)=r) (ht : (t:ZMod 128)*r=1) :
    HasMH 128 (a+t*r) := by
  let u : Fin (t+1) → ℕ := Fin.cons a (fun _ => r)
  have hc : ∀ i, HasMH 128 (u i+1) := Fin.cases large (fun _ => small)
  have hz : ∀ i, (u i : ZMod 128) = r := Fin.cases ha (fun _ => rfl)
  have cnt : ((t+1:ℕ):ZMod 128)*r=r+1 := by push_cast; linear_combination ht
  simpa [u,Fin.sum_univ_succ] using HadamardUnequalCores.skew_conference u (r:ZMod 128)
    outerMatrix hc hz cnt

private theorem two : HasMH 128 2 := by
  let H : Matrix (Fin 2) (Fin 2) (ZMod 128) := !![1,1;1,-1]
  refine ⟨H, ?_, by decide +kernel⟩
  intro i j; fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- An explicit finite reduction. The only unrestricted numerical input is the
requested positive order. All hypotheses concern listed witnesses. -/
theorem all_orders_of_modular_inputs
    (modular : ∀ s ∈ ordinaryOrders, HasMH 128 s)
    (n : ℕ) (hn : 0<n) (h4 : 4∣n) : HasMH 128 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases evenQuarter : 8∣n
    · simpa [show 2*(n/2)=n by omega] using tensor two (ih (n/2) (by omega) (by omega) (by omega))
    have hodd : n%8=4 := by omega
    let s := n%128
    have hs : s<128 := Nat.mod_lt _ (by decide)
    have hmod : (n:ZMod 128)=(s:ZMod 128) := (ZMod.natCast_mod n 128).symm
    by_cases H : s=4
    · exact base_four _ (by simpa [H] using hmod)
    have so : s%8=4 := by dsimp [s]; omega
    obtain ⟨bl,bu,bd,dp,du,dd,inv,rs⟩ := residue_data s hs so
    let d := period s
    by_cases short : n≤d
    · have hn' : n/8<944 := by dsimp [d] at short; omega
      have yes := of_decide_eq_true (List.all_eq_true.mp baseCatalogue (n/8)
        (List.mem_range.mpr hn'))
      have repr_n : 8*(n/8)+4=n := by omega
      rw [repr_n] at yes
      exact base_case (yes H short) hodd modular
    have dlt : d<n := by omega
    let a := n-d-1
    have pred : a+1=n-d := by dsimp [a]; omega
    have smaller : HasMH 128 (a+1) := by
      rw [pred]
      apply ih _ (by dsimp [d]; omega) (by omega)
      have : 4 ∣ d := dvd_trans (by decide : 4∣128) dd
      omega
    have hspos : 0<s := by omega
    have small : HasMH 128 (s-1+1) := by
      rw [show s-1+1=s by omega]
      apply ih _ (by dsimp [d] at dlt; omega) hspos (by omega)
    have dm : (d:ZMod 128)=0 := (ZMod.natCast_eq_zero_iff d 128).mpr dd
    have har : (a:ZMod 128)=((s-1:ℕ):ZMod 128) := by
      have eq1 : a+1+d=n := by dsimp [a]; omega
      have eq2 : s-1+1=s := by omega
      have x := congrArg (fun k : ℕ => (k:ZMod 128)) eq1
      have y := congrArg (fun k : ℕ => (k:ZMod 128)) eq2
      push_cast at x y
      linear_combination x - y + hmod - dm
    have invZ : ((((outer s-1)*(s-1)):ℕ):ZMod 128)=1 :=
      (ZMod.natCast_eq_natCast_iff _ 1 128).mpr inv
    have outerEq : outer s-1+1=outer s := by omega
    have sk : HasSkewHadamard (outer s-1+1) := outerEq.symm ▸ HadamardSmallSkew.exists_of_four_dvd _ (by omega) bd bu
    have sum : a+(outer s-1)*(s-1)=n := by
      dsimp [a,d,period] at *
      have p : 0<(outer s-1)*(s-1) := by omega
      omega
    rw [←sum]
    exact one_small_size sk smaller small har (by simpa using invZ)

/-- Ordinary matrices from the published census also supply the finite inputs. -/
theorem all_orders_of_census (ordinary : ∀ s ∈ ordinaryOrders, HasMH 0 s)
    (n : ℕ) (hn : 0<n) (h4 : 4∣n) : HasMH 128 n :=
  all_orders_of_modular_inputs (fun s hs => reduce_integer (ordinary s hs)) n hn h4

/-- The integer Gram-matrix form. The hypotheses are ordinary sign matrices
at the explicitly listed orders. -/
theorem all_orders_of_census_integer
    (ordinary : ∀ s ∈ ordinaryOrders, ∃ A : Matrix (Fin s) (Fin s) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      (∀ i j, (A * A.transpose) i j = (if i=j then (s : ℤ) else 0)))
    (n : ℕ) (hn : 0<n) (h4 : 4∣n) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, (∀ i j, H i j=1 ∨ H i j= -1) ∧
      ∀ i j, (H * H.transpose) i j ≡ (if i=j then (n : ℤ) else 0) [ZMOD 128] := by
  apply (hasMH_iff_integer 128 n).mp
  refine all_orders_of_census (fun s hs => ?_) n hn h4
  obtain ⟨A, sign, gram⟩ := ordinary s hs
  apply (hasMH_iff_integer 0 s).mpr
  exact ⟨A, sign, fun i j => by rw [gram]⟩

#print axioms ordinary_input_count
#print axioms november_inputs
#print axioms all_orders_of_census
#print axioms all_orders_of_census_integer

end HadamardMod128Reduction
