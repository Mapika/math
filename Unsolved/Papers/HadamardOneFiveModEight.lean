import Unsolved.Papers.HadamardCompositeEvenSpectrum
import Unsolved.Papers.HadamardPhaseMultiplication
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# One prime five modulo eight and any product supported at three modulo four

The phase multiplier introduces a nonsquare at the first prime, while
independent involutions control all the prime-power factors in the
complement. This gives the complete eventual spectrum with arbitrary
exponents in that complement. The first prime occurs to exponent one.
-/

namespace HadamardOneFiveModEight
open HadamardModular HadamardLocalSigns

/-- Signed squares and their doubles occupy the required classes.
The square factor may vanish on any subset of the local rings. -/
theorem occupied {m n : ℕ} (hm : Odd m) (hn : n%4=2)
    (ss : SignedSquare m n ∨ SignedSquare m (2*n)) :
    ∃ t : ℕ, t≡n [MOD 4*m] ∧ HasMH m t := by
  have two := (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm)
  let w := two.unit
  let u : ZMod m := ↑w⁻¹
  have hw : (w:ZMod m)=2 := two.unit_spec
  have inv : (2:ZMod m)*u=1 := hw ▸ w.mul_inv
  rcases ss with ⟨c,x,hc,hx⟩|⟨c,x,hc,hx⟩
  · obtain ⟨s,s4,sr,HS⟩ := HadamardInvolutionSeed.seed hm c hc
    apply HadamardCompositeEvenSpectrum.square_orbit hm hn s4 HS (x*u)
    rw [hx,sr]
    calc
      _ = c*x^2*((2:ZMod m)*u)^2 := by rw [inv]; ring
      _ = _ := by ring
  · obtain ⟨s,s4,sr,HS⟩ := HadamardInvolutionSeed.seed hm c hc
    have ev : Even s := Nat.even_iff.mpr (by omega)
    have phase := HadamardPhaseMultiplication.identity_multiplier ev HS
    have ph4 : ((m+2)*s)%4=2 := by
      rw [Nat.mul_mod,s4]
      have om := Nat.odd_iff.mp hm
      rcases (show (m+2)%4=1 ∨ (m+2)%4=3 by omega) with h|h <;> rw [h]
    apply HadamardCompositeEvenSpectrum.square_orbit hm hn ph4 phase (x*u^2)
    push_cast at hx ⊢
    rw [ZMod.natCast_self,zero_add,sr]
    calc
      _ = (n:ZMod m)*((2:ZMod m)*u)^4 := by rw [inv]; ring
      _ = _ := by linear_combination (8*u^4)*hx

private theorem combine {p Q n : ℕ} (cop : p.Coprime Q)
    (hs : IsSquare (n:ZMod p)) (hq : SignedSquare Q n) : SignedSquare (p*Q) n := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨c,y,cc,hy⟩ := hq
  let f := ZMod.chineseRemainder cop
  refine ⟨f.symm ((1:ZMod p),c),f.symm (x,y),f.injective ?_,f.injective ?_⟩
  · rw [map_pow,map_one,f.apply_symm_apply]; exact Prod.ext (by simp) cc
  · rw [map_natCast,map_mul,map_pow,f.apply_symm_apply,f.apply_symm_apply]
    exact Prod.ext (by simpa [pow_two] using hx) hy

private theorem double_valuations {Q n : ℕ} (hn : n≠0)
    (primes : ∀ q : ℕ, q.Prime → q∣Q → q%4=3) (hv : EvenValuations Q n) :
    EvenValuations Q (2*n) := by
  intro q qp e he
  rcases hv q qp e he with full|even
  · exact Or.inl (full.trans (dvd_mul_left n 2))
  by_cases ep : e=0
  · exact Or.inl (by simp [ep])
  have qm := primes q qp ((dvd_pow_self q ep).trans he)
  have nd : ¬q∣2 := fun h => (by omega : ¬q≤2) (Nat.le_of_dvd (by decide) h)
  right
  rwa [Nat.factorization_mul (by decide) hn,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd,zero_add]

private theorem signed_alternative {p Q n : ℕ} [Fact p.Prime] (hp : p%8=5)
    (hQ : Odd Q) (primes : ∀ q : ℕ, q.Prime → q∣Q → q%4=3)
    (hn : n%4=2) (hv : EvenValuations Q n) :
    SignedSquare (p*Q) n ∨ SignedSquare (p*Q) (2*n) := by
  have prime := (Fact.out : p.Prime)
  have cop : p.Coprime Q := prime.coprime_iff_not_dvd.mpr (fun h => by have := primes p prime h; omega)
  by_cases sq : IsSquare (n:ZMod p)
  · exact Or.inl (combine cop sq (signed_of_valuations hQ primes hv))
  right
  have not2 : ¬IsSquare (2:ZMod p) := fun h => by
    have := (ZMod.exists_sq_eq_two_iff (by omega : p≠2)).mp h
    omega
  have nz : (n:ZMod p)≠0 := fun h => sq (h ▸ IsSquare.zero)
  have t0 : (2:ZMod p)≠0 := fun h => not2 (h ▸ IsSquare.zero)
  have ds : IsSquare ((2:ZMod p)*n) :=
    (quadraticChar_one_iff_isSquare (mul_ne_zero t0 nz)).mp (by
      rw [map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr not2,quadraticChar_neg_one_iff_not_isSquare.mpr sq]
      decide)
  exact combine cop (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using ds)
    (signed_of_valuations hQ primes (double_valuations (by omega) primes hv))

/-- The exact eventual spectrum. No condition is imposed at the prime p
on twice-odd orders, including multiples of p. -/
theorem spectrum {p Q : ℕ} [Fact p.Prime] (hp : p%8=5) (hQ : Odd Q)
    (primes : ∀ q : ℕ, q.Prime → q∣Q → q%4=3) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH (p*Q) n ↔
      4∣n ∨ (Even n ∧ EvenValuations Q n) ∨ (Odd n ∧ IsSquare (n:ZMod (p*Q)))) := by
  let m := p*Q
  have hm : Odd m := (Nat.odd_iff.mpr (by omega : p%2=1)).mul hQ
  obtain ⟨O,hO⟩ := HadamardCompositeOddSpectrum.spectrum hm
  obtain ⟨E,hE⟩ := HadamardOrderPeriod.occupied_classes hm
  obtain ⟨F,hF⟩ := HadamardOddPartAsymptotic.spectrum hm
  refine ⟨max O (max E F),fun n hn => ?_⟩
  by_cases n4 : 4∣n
  · obtain ⟨A,sg,gr⟩ := (hasMH_iff_integer ..).mp ((hF n (by omega)).mpr n4)
    exact ⟨fun _ => Or.inl n4,fun _ => (hasMH_iff_integer ..).mpr
      ⟨A,sg,fun i j => (gr i j).of_dvd (by exact_mod_cast dvd_mul_left m 4)⟩⟩
  rcases Nat.even_or_odd n with ev|od
  · have two : n%4=2 := by obtain ⟨k,hk⟩ := ev; omega
    simp only [n4,false_or,ev,true_and,Nat.not_odd_iff_even.mpr ev,false_and,or_false]
    constructor
    · intro H
      obtain ⟨A,sg,gr⟩ := (hasMH_iff_integer ..).mp H
      have HQ : HasMH Q n := (hasMH_iff_integer ..).mpr ⟨A,sg,fun i j => (gr i j).of_dvd
        (by exact_mod_cast dvd_mul_left Q p)⟩
      exact necessary primes two HQ
    · intro hv
      exact (hE n (by omega)).mpr (occupied hm two (signed_alternative hp hQ primes two hv))
  · simpa only [n4,false_or,Nat.not_even_iff_odd.mpr od,false_and,od,true_and] using hO n (by omega) od

theorem integer_matrices {p Q : ℕ} [Fact p.Prime] (hp : p%8=5) (hQ : Odd Q)
    (primes : ∀ q : ℕ, q.Prime → q∣Q → q%4=3) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n →
      ((∃ H : Matrix (Fin n) (Fin n) ℤ, (∀ i j,H i j=1 ∨ H i j= -1) ∧
        ∀ i j,(H*H.transpose) i j ≡ (if i=j then (n:ℤ) else 0) [ZMOD (p*Q:ℕ)]) ↔
      4∣n ∨ (Even n ∧ EvenValuations Q n) ∨ (Odd n ∧ IsSquare (n:ZMod (p*Q)))) := by
  simpa only [hasMH_iff_integer] using spectrum hp hQ primes

#print axioms occupied
#print axioms spectrum
#print axioms integer_matrices
end HadamardOneFiveModEight
