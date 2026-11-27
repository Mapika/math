import Unsolved.Papers.HadamardInvolutionSeed
import Unsolved.Papers.HadamardLocalSigns
import Unsolved.Papers.HadamardOrderPeriod
import Mathlib.Data.Nat.Squarefree

/-!
# Complete order spectra at products of primes three modulo four

At every fixed odd modulus, signed square classes with independent signs
at the prime powers occur at every sufficiently large twice-odd order.
When all the primes are three modulo four, this meets the self-dual-code
obstruction at every valuation and supplies a full classification.
-/
namespace HadamardCompositeEvenSpectrum
open HadamardModular HadamardLocalSigns

/-- Multiply a twice-odd seed by an odd square-order matrix representing
a prescribed root, which may be a nonunit. -/
theorem square_orbit {m n s : ℕ} (hm : Odd m) (hn : n%4=2) (hs : s%4=2)
    (H : HasMH m s) (x : ZMod m) (hx : (n:ZMod m)=s*x^2) :
    ∃ t : ℕ, t≡n [MOD 4*m] ∧ HasMH m t := by
  have mp : 0<m := by obtain ⟨v,hv⟩ := hm; omega
  let : NeZero m := ⟨mp.ne'⟩
  obtain ⟨t,ht,tx,HT⟩ := HadamardSingularSquareSeed.root_seed hm x.val
  rw [ZMod.natCast_zmod_val] at tx
  refine ⟨s*(t*t),(Nat.modEq_and_modEq_iff_modEq_mul
    ((Nat.coprime_two_left.mpr hm).pow_left 2 : (4:ℕ).Coprime m)).mp ⟨?_,?_⟩,tensor H HT⟩
  · change (s*(t*t))%4=n%4
    rw [Nat.mul_mod,Nat.mul_mod t t,hs,hn]
    obtain ⟨j,hj⟩ := ht
    rcases (show t%4=1 ∨ t%4=3 by omega) with h|h <;> rw [h]
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    rw [tx,hx,pow_two]

/-- One threshold suffices for all local choices of signs. -/
theorem signed_squares {m : ℕ} (hm : Odd m) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → n%4=2 → SignedSquare m n → HasMH m n := by
  obtain ⟨B,hB⟩ := HadamardOrderPeriod.occupied_classes hm
  refine ⟨B,fun n hn hn4 ss => (hB n hn).mpr ?_⟩
  obtain ⟨c,x,cc,hx⟩ := ss
  obtain ⟨s,hs,sr,H⟩ := HadamardInvolutionSeed.seed hm c cc
  have hu := (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm)
  let u := hu.unit
  have two : (2:ZMod m)*(↑u⁻¹:ZMod m)=1 := by
    change ((2:ℕ):ZMod m)*(↑u⁻¹:ZMod m)=1
    rw [← hu.unit_spec]; exact u.mul_inv
  apply square_orbit hm hn4 hs H (x*(↑u⁻¹:ZMod m))
  rw [hx,sr]
  calc
    c*x^2 = c*x^2*((2:ZMod m)*↑u⁻¹)^2 := by rw [two]; ring
    _ = _ := by ring

/-- Exact local criterion for orders of either parity, once m is fixed. -/
theorem spectrum {m : ℕ} (hm : Odd m)
    (primes : ∀ p : ℕ, p.Prime → p∣m → p%4=3) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH m n ↔
      4∣n ∨ (Even n ∧ EvenValuations m n) ∨ (Odd n ∧ IsSquare (n:ZMod m))) := by
  obtain ⟨O,hO⟩ := HadamardCompositeOddSpectrum.spectrum hm
  obtain ⟨E,hE⟩ := signed_squares hm
  obtain ⟨F,hF⟩ := HadamardOddPartAsymptotic.spectrum hm
  refine ⟨max O (max E F),fun n hn => ?_⟩
  by_cases n4 : 4∣n
  · obtain ⟨A,sg,gr⟩ := (hasMH_iff_integer ..).mp ((hF n (by omega)).mpr n4)
    exact ⟨fun _ => Or.inl n4,fun _ => (hasMH_iff_integer ..).mpr
      ⟨A,sg,fun i j => (gr i j).of_dvd (by exact_mod_cast dvd_mul_left m 4)⟩⟩
  rcases Nat.even_or_odd n with ev|od
  · have two : n%4=2 := by obtain ⟨k,hk⟩ := ev; omega
    simp only [n4,false_or,ev,true_and,Nat.not_odd_iff_even.mpr ev,false_and,or_false]
    exact ⟨necessary primes two,fun hv => hE n (by omega) two (signed_of_valuations hm primes hv)⟩
  · simpa only [n4,false_or,Nat.not_even_iff_odd.mpr od,false_and,od,true_and] using
      hO n (by omega) od

/-- At a squarefree product of any number of such primes all even orders
occur in the tail. -/
theorem squarefree_spectrum {m : ℕ} (hm : Odd m) (sf : Squarefree m)
    (primes : ∀ p : ℕ, p.Prime → p∣m → p%4=3) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH m n ↔ Even n ∨ IsSquare (n:ZMod m)) := by
  obtain ⟨B,hB⟩ := spectrum hm primes
  have ok (n : ℕ) : EvenValuations m n := by
    intro p hp e he
    have small : e<2 := by
      by_contra! le
      exact (Nat.squarefree_iff_prime_squarefree.mp sf p hp)
        (by simpa only [sq] using (pow_dvd_pow p le).trans he)
    by_cases d : p∣n
    · exact Or.inl ((show p^e∣p from (by simpa only [pow_one] using pow_dvd_pow p (by omega : e≤1))).trans d)
    · exact Or.inr (by simp [Nat.factorization_eq_zero_of_not_dvd d])
  refine ⟨B,fun n hn => (hB n hn).trans ?_⟩
  rcases Nat.even_or_odd n with ev|od
  · simp [ev,ok]
  · have h4 : ¬4∣n := fun h => (Nat.not_even_iff_odd.mpr od)
      (even_iff_two_dvd.mpr ((by decide : 2∣4).trans h))
    simp [h4,od,Nat.not_even_iff_odd.mpr od]

theorem integer_matrices {m : ℕ} (hm : Odd m)
    (primes : ∀ p : ℕ, p.Prime → p∣m → p%4=3) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n →
      ((∃ H : Matrix (Fin n) (Fin n) ℤ, (∀ i j,H i j=1 ∨ H i j= -1) ∧
        ∀ i j,(H*H.transpose) i j ≡ (if i=j then (n:ℤ) else 0) [ZMOD m]) ↔
      4∣n ∨ (Even n ∧ EvenValuations m n) ∨ (Odd n ∧ IsSquare (n:ZMod m))) := by
  simpa only [hasMH_iff_integer] using spectrum hm primes

#print axioms square_orbit
#print axioms signed_squares
#print axioms spectrum
#print axioms squarefree_spectrum
#print axioms integer_matrices
end HadamardCompositeEvenSpectrum
