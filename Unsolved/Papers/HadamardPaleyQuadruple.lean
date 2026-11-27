import Unsolved.Papers.HadamardGoethalsSeidel

/-!
# Three elementary words and a Paley word at modulus 128

For a finite field of size q congruent to three modulo four, two constant
sign words, one word with a single negative sign, and one Paley sign word
have combined periodic autocorrelation 3q−5 away from zero. The
Goethals–Seidel array therefore gives a modular Hadamard matrix at
order 4q whenever the modulus divides 3q−5. The finite field of order
599 supplies a matrix of order 2396 modulo 128. Replacing both constant
words by negative singletons gives the complementary family with sum 3q−13.
-/

namespace HadamardPaleyQuadruple
open scoped BigOperators
open HadamardGoethalsSeidel

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

private def singleMinus (x : F) : ZMod m := if x=0 then -1 else 1

private theorem single_corr (s : F) (hs : s≠0) :
    corr (singleMinus (m:=m)) singleMinus s = (Fintype.card F:ZMod m)-4 := by
  have entry (t : F) : singleMinus (m:=m) t * singleMinus (t+s) =
      1 - (if t=0 then 2 else 0) - (if t= -s then 2 else 0) := by
    by_cases h0 : t=0
    · subst t; norm_num [singleMinus,hs]
    · by_cases h : t= -s
      · subst t; norm_num [singleMinus,hs]
      · have hn : t+s ≠ 0 := fun e => h (eq_neg_of_add_eq_zero_left e)
        simp [singleMinus,h0,h,hn]
  simp [corr,entry,Finset.sum_sub_distrib]
  ring

/-- A Paley word and either one or three negative singletons. The remaining
words are constant. The nonzero correlations sum to `3q-5` and `3q-13`,
respectively. -/
theorem of_field_singletons (three : Bool) (ho : ringChar F ≠ 2) (h4 : Fintype.card F%4=3)
    (hm : 3*(Fintype.card F:ZMod m)-(if three then 13 else 5)=0) : HadamardModular.HasMH m (4*Fintype.card F) := by
  let a (x : F) : ZMod m := if three then singleMinus x else 1
  have ha : IsSign a := by
    intro x; cases three <;> by_cases hx : x=0 <;> simp [a,singleMinus,hx]
  let b (x : F) : ZMod m := HadamardModSeven.Paley.signSequence x
  have hb : IsSign b := by
    intro x
    rcases HadamardModSeven.Paley.sign_values x with h | h
    · left; simp [b,h]
    · right; simp [b,h]
  apply construct (a:=a) (b:=a) (c:=singleMinus) (d:=b) ha
      ha (fun x => by by_cases h : x=0 <;> simp [singleMinus,h]) hb
  intro s hs
  have hp := HadamardModSeven.Paley.sign_correlation ho h4 0 (-s)
      (by simpa using hs : (0:F) ≠ -s)
  have hc : corr b b s = -1 := by
    simpa [b,corr,← Int.cast_mul,← Int.cast_sum] using
      congrArg (fun z : ℤ => (z : ZMod m)) hp
  rw [single_corr s hs,hc]
  cases three <;> simp only [Bool.false_eq_true,↓reduceIte] at hm
  · simp only [a,Bool.false_eq_true,↓reduceIte,corr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    linear_combination hm
  · simp only [a,↓reduceIte,single_corr s hs]
    linear_combination hm

/-- Two constants, one negative singleton, and a quadratic-character word. -/
theorem of_field (ho : ringChar F ≠ 2) (h4 : Fintype.card F%4=3)
    (hm : 3*(Fintype.card F:ZMod m)-5=0) : HadamardModular.HasMH m (4*Fintype.card F) :=
  of_field_singletons false ho h4 hm

/-- When q=599 the combined nonzero autocorrelation is 1792=14·128. -/
theorem order2396 : HadamardModular.HasMH 128 2396 := by
  let : Fact (Nat.Prime 599) := ⟨by norm_num⟩
  simpa using of_field (F:=ZMod 599) (m:=128) (by rw [ZMod.ringChar_zmod_n]; decide)
    (by simp) (by simp; decide)

#print axioms of_field_singletons
#print axioms of_field
#print axioms order2396

end HadamardPaleyQuadruple
