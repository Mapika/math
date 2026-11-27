import Unsolved.Papers.HadamardCompositeOddSpectrum
import Unsolved.Papers.HadamardOddPartAsymptotic
import Unsolved.Papers.HadamardAvoidingIncrement
import Unsolved.Papers.HadamardTwiceOddSeeds

/-!
# Eventual periodicity of the order spectrum at every odd modulus

A single matrix at an order two modulo four suffices to fill its entire
class modulo 4m beyond a threshold. Combining this with the odd-order
criterion and the four-divisible construction treats every order.
-/
namespace HadamardOrderPeriod
open HadamardModular

/-- A single twice-odd seed gives the full tail in its class modulo 4m. -/
theorem twice_odd {m t : ℕ} (hm : Odd m) (ht : Odd t) (H : HasMH m (2*t)) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → n≡2*t [MOD 4*m] → HasMH m n := by
  obtain ⟨s,p,q,K,HC,hp,hq,hp4,hq4,prod,res,hK,_,cop,eq⟩ :=
    HadamardAvoidingIncrement.choose hm ht (2*t)
  have mp : 0<m := by obtain ⟨v,hv⟩ := hm; omega
  have ed : 4*m∣m*(16*K) := ⟨4*K,by ring⟩
  apply HadamardCompositeOddSpectrum.tail_of_increment hm (by positivity)
    (dvd_mul_left m 4) ed HC hp hq hp4 hq4 prod res eq
  exact fun _ hz => HadamardTwiceOddSeeds.seed hm ht hK cop H hz

private theorem from_matrix {m t : ℕ} (hm : Odd m) (H : HasMH m t) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → n≡t [MOD 4*m] → HasMH m n := by
  by_cases h4 : 4∣t
  · obtain ⟨B,hB⟩ := HadamardOddPartAsymptotic.spectrum hm
    refine ⟨B,fun n hn hr => ?_⟩
    have n4 := ((hr.of_mul_right m).dvd_iff (dvd_refl 4)).mpr h4
    obtain ⟨A,sign,gram⟩ := (hasMH_iff_integer ..).mp ((hB n hn).mpr n4)
    exact (hasMH_iff_integer ..).mpr ⟨A,sign,fun i j =>
      (gram i j).of_dvd (by exact_mod_cast dvd_mul_left m 4)⟩
  rcases Nat.even_or_odd t with ev|ot
  · obtain ⟨k,hk⟩ := ev
    have eq : t=2*k := by omega
    have ok : Odd k := Nat.odd_iff.mpr (by omega)
    rw [eq] at H ⊢
    exact twice_odd hm ok H
  · have sq := HadamardSingularDet.square_of_odd_modulus hm ot H
    obtain ⟨B,hB⟩ := HadamardCompositeOddSpectrum.eventually_squares hm
    exact ⟨B,fun n hn hr => hB n hn (((ZMod.natCast_eq_natCast_iff ..).mpr
      (hr.of_mul_left 4)).symm ▸ sq)⟩

/-- Past one modulus-dependent threshold a class occurs exactly when it
has a witness at any order, including below that threshold. -/
theorem occupied_classes {m : ℕ} (hm : Odd m) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH m n ↔ ∃ t : ℕ, t≡n [MOD 4*m] ∧ HasMH m t) := by
  have mp : 0<m := by obtain ⟨v,hv⟩ := hm; omega
  let C := 4*m
  have cp : 0<C := by dsimp [C]; positivity
  obtain ⟨B,hB⟩ := HadamardSemigroup.finite_class_threshold (P:=HasMH m) cp
    (fun z => ∃ t : ℕ, t≡z.val [MOD C] ∧ HasMH m t) (by
      rintro z ⟨t,ht,H⟩
      obtain ⟨B,h⟩ := from_matrix hm H
      exact ⟨B,fun n hn hr => h n hn (hr.trans ht.symm)⟩)
  refine ⟨B,fun n hn => ⟨fun H => ⟨n,Nat.ModEq.refl n,H⟩,?_⟩⟩
  rintro ⟨t,ht,H⟩
  exact hB n hn ⟨t,ht.trans (Nat.mod_modEq n C).symm,H⟩

/-- The modulus 4m is an eventual period. The least period may be smaller. -/
theorem periodic {m : ℕ} (hm : Odd m) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH m n ↔ HasMH m (n+4*m)) := by
  obtain ⟨B,hB⟩ := occupied_classes hm
  refine ⟨B,fun n hn => ?_⟩
  rw [hB n hn,hB (n+4*m) (by omega)]
  have eq : n+4*m≡n [MOD 4*m] := by simp [Nat.ModEq]
  exact exists_congr (fun t => and_congr_left (fun _ => ⟨fun h => h.trans eq.symm,fun h => h.trans eq⟩))

/-- Eventual periodicity for actual integer sign matrices. -/
theorem integer_matrices {m : ℕ} (hm : Odd m) :
    let existsMatrix := fun k : ℕ => ∃ H : Matrix (Fin k) (Fin k) ℤ,
      (∀ i j,H i j=1 ∨ H i j= -1) ∧
      ∀ i j,(H*H.transpose) i j ≡ (if i=j then (k:ℤ) else 0) [ZMOD m]
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (existsMatrix n ↔ existsMatrix (n+4*m)) := by
  simpa only [hasMH_iff_integer] using periodic hm

#print axioms integer_matrices
#print axioms twice_odd
#print axioms occupied_classes
#print axioms periodic
end HadamardOrderPeriod
