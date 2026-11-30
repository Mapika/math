import Unsolved.Papers.HadamardRealCoreExtension
import Unsolved.Papers.HadamardModularSeeds
import Unsolved.Papers.HadamardJoinedArrays
import Unsolved.Papers.HadamardMaskCheck
import Unsolved.Papers.HadamardGolayData
import Mathlib.FieldTheory.Finite.GaloisField

/-!
STATUS: KNOWN

# Construction steps used at modulus twenty-three

Nothing here is new mathematics. The file specializes known constructions
to the residue ring modulo 23 so that the finite induction in
`HadamardModTwentyThree.lean` can call them. It follows
`HadamardModSeventeenSteps.lean`, whose statements fix the modulus 17.

* `core_step`: the skew-core extension of `HadamardRealCoreExtension.step`
  in the form used by the derivation table. An ordinary skew Hadamard matrix
  of order `p+1` and a 23-modular matrix of order `q+1` with `pq ≡ 1` turn
  order `t ≡ q+1` into order `t − 1 + pq`. The extension lemma is due to Lee
  and Szöllősi (https://arxiv.org/abs/1307.1981, Lemma 3.6) and Kuperberg
  (https://arxiv.org/abs/1409.0148); the block is that of Kline's lemma "skew
  assembly" (https://doi.org/10.5281/zenodo.24421216), which he calls classical.
* `square_step`: the regular square of a 23-modular matrix `H` of order
  `t ≡ 1`, with entries `H(a,b) H(a,c) H(b,d) H(c,d)`, has row sums `t` and
  orthogonal rows, so it turns an order that is 1 modulo 23 into that order
  plus `t² − 1`. The identities are those of `HadamardRegularSquare.lean`,
  read over the residue ring. `square24_step` is the case `t = 24` with the
  Paley matrix of the field of order 23, and adds 575.
* `of_words`: the Goethals–Seidel array of four elementary words on a finite
  field of order `q ≡ 3 (mod 4)`: a constant word (autocorrelation `q`), a
  word with a single negative sign (`q − 4`), or the Paley word (`−1`).
* `of_golay`: the two-circulant array of a periodic Golay pair, applied to
  the published pairs of lengths 58, 202 and 226 already certified in
  `HadamardGolayData.lean` (length 58: Lumsden, Kotsireas and Bright,
  https://doi.org/10.5281/zenodo.12792345; lengths 202 and 226: Đoković and
  Kotsireas, https://arxiv.org/abs/1310.5773, §§3.5 and 3.6).
* `joined`: packed-mask form of `HadamardJoinedArrays.construct` at
  modulus 23, following `HadamardJoinedMasks.lean` (which fixes modulus 128).
  With a second group of order one this is the Goethals–Seidel array with a
  border of width four, cited in `search/Wiki2/hadamard_small_prime_cover.md`
  as Theorem 5 of Egan, Kotsireas, London and Ó Catháin
  (https://arxiv.org/html/2610.27175v2#S2); the general join is
  `HadamardJoinedArrays.lean`.
-/

namespace HadamardModTwentyThreeSteps

open HadamardModular HadamardGoethalsSeidel HadamardMaskCheck
open HadamardJoinedArrays HadamardRealCoreExtension
open scoped BigOperators

/-! ## Extension steps -/

/-- The skew-core step in the form used by the derivation table. -/
theorem core_step {p q t : ℕ} (hP : HasSkewHadamard (p+1)) (hQ : HasMH 23 (q+1))
    (hpq : (p*q)%23=1) (ht0 : 0<t) (htr : t%23=(q+1)%23) (h : HasMH 23 t) :
    HasMH 23 (t-1+p*q) := by
  have ht' : t-1+1=t := by omega
  have hpred : (t-1:ℕ) ≡ q [MOD 23] := Nat.ModEq.add_right_cancel' 1 (by
    rw [ht']; exact htr)
  exact step hP hQ
    (by simpa using (ZMod.natCast_eq_natCast_iff (p*q) 1 23).mpr hpq)
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hpred) (ht' ▸ h)

/-- The regular square of a 23-modular matrix of order `t ≡ 1` as an
extension block for orders that are 1 modulo 23. -/
theorem square_step {t n : ℕ} (hH : HasMH 23 t) (ht : (t:ZMod 23)=1)
    (hn : (n:ZMod 23)=0) (h : HasMH 23 (n+1)) : HasMH 23 (n+t^2) := by
  obtain ⟨H,hH⟩ := hH
  have hg (i j : Fin t) : ∑ u, H i u * H j u =
      if i=j then (Fintype.card (Fin t) : ZMod 23) else 0 := hH.gram i j
  have hc : (Fintype.card (Fin t) : ZMod 23)=1 := by simpa using ht
  have hs := extend_sign h (HadamardRegularSquare.regularSquare H)
    (HadamardRegularSquare.regularSquare_sign H hH.sign)
    (fun i => by rw [HadamardRegularSquare.regularSquare_row H hH.sign hg, hc])
    (fun i j hij => by
      rw [HadamardRegularSquare.regularSquare_gram H hH.sign hg, if_neg hij, hn, neg_zero])
    (by simp [Fintype.card_prod, ht])
  simpa [pow_two] using hs

/-- The regular square of the Paley matrix of order 24: an order that is
1 modulo 23 grows by 575. -/
theorem square24_step {n : ℕ} (hn : n%23=1) (h : HasMH 23 n) : HasMH 23 (n+575) := by
  cases n with
  | zero => contradiction
  | succ k =>
    have : Fact (Nat.Prime 23) := ⟨by decide⟩
    have h24 : HasMH 23 (23+1) := paley 23 (by decide)
    have hk : (k:ZMod 23)=0 := (ZMod.natCast_eq_zero_iff k 23).mpr (by omega)
    have hs := square_step h24 (by decide) hk h
    rw [show k+1+575 = k+(23+1)^2 by ring]
    exact hs

/-! ## Four elementary words on a finite field -/

section Words

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Code 0 is the constant word, code 1 has one negative sign at zero, and
every other code is the Paley word. -/
def word (code : ℕ) (x : F) : ZMod 23 :=
  if code=0 then 1 else if code=1 then (if x=0 then -1 else 1)
  else (HadamardModSeven.Paley.signSequence x : ℤ)

/-- The common nonzero autocorrelation of a word, as a residue modulo 23. -/
def wordValue (q code : ℕ) : ℕ := if code=0 then q else if code=1 then q+19 else 22

theorem word_sign (code : ℕ) : IsSign (word (F:=F) code) := by
  intro x
  unfold word
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · rcases HadamardModSeven.Paley.sign_values x with h | h
    · left; simp [h]
    · right; simp [h]

private theorem single_corr (s : F) (hs : s≠0) :
    corr (fun x : F => if x=0 then (-1:ZMod 23) else 1) (fun x => if x=0 then -1 else 1) s =
      (Fintype.card F:ZMod 23)-4 := by
  have entry (t : F) : (if t=0 then (-1:ZMod 23) else 1) * (if t+s=0 then -1 else 1) =
      1 - (if t=0 then 2 else 0) - (if t= -s then 2 else 0) := by
    by_cases h0 : t=0
    · subst t; norm_num [hs, hs.symm]
    · by_cases h : t= -s
      · subst t; norm_num [hs]
      · have hn : t+s ≠ 0 := fun e => h (eq_neg_of_add_eq_zero_left e)
        simp [h0,h,hn]
  simp [corr,entry,Finset.sum_sub_distrib]
  ring

theorem word_corr (ho : ringChar F ≠ 2) (h4 : Fintype.card F%4=3) (code : ℕ)
    (s : F) (hs : s≠0) :
    corr (word code) (word code) s = (wordValue (Fintype.card F) code : ZMod 23) := by
  by_cases h0 : code=0
  · simp [corr,word,wordValue,h0]
  by_cases h1 : code=1
  · have h := single_corr s hs
    have e : (19:ZMod 23) = -4 := by decide
    have hw : word (F:=F) code = fun x => if x=0 then (-1:ZMod 23) else 1 := by
      funext x; simp [word,h1]
    rw [hw,h]
    simp only [wordValue,h1,one_ne_zero,if_false,if_true,Nat.cast_add,Nat.cast_ofNat]
    rw [e]; ring
  · have hp := HadamardModSeven.Paley.sign_correlation ho h4 0 (-s)
      (by simpa using hs : (0:F) ≠ -s)
    have hw : word (F:=F) code =
        fun x => ((HadamardModSeven.Paley.signSequence x : ℤ) : ZMod 23) := by
      funext x; simp [word,h0,h1]
    have hc : corr (word (F:=F) code) (word code) s = -1 := by
      rw [hw]
      simpa [corr,← Int.cast_mul,← Int.cast_sum] using
        congrArg (fun z : ℤ => (z : ZMod 23)) hp
    rw [hc]
    simp only [wordValue,h0,h1,if_false]
    decide

/-- The Goethals–Seidel array of four elementary words. -/
theorem of_words (ho : ringChar F ≠ 2) (h4 : Fintype.card F%4=3) (a b c d : ℕ)
    (h : (wordValue (Fintype.card F) a + wordValue (Fintype.card F) b +
      wordValue (Fintype.card F) c + wordValue (Fintype.card F) d)%23=0) :
    HasMH 23 (4*Fintype.card F) := by
  apply construct (word_sign a) (word_sign b) (word_sign c) (word_sign d)
  intro s hs
  rw [word_corr ho h4 a s hs,word_corr ho h4 b s hs,word_corr ho h4 c s hs,
    word_corr ho h4 d s hs]
  have hz := (ZMod.natCast_eq_zero_iff _ 23).mpr (Nat.dvd_of_mod_eq_zero h)
  simpa only [Nat.cast_add] using hz

end Words

/-- Four elementary words on the field of order `p^k`. -/
theorem words_prime_power (p k : ℕ) [Fact p.Prime] (hp : p≠2) (hk : k≠0) (h4 : p^k%4=3)
    (a b c d : ℕ)
    (h : (wordValue (p^k) a + wordValue (p^k) b + wordValue (p^k) c + wordValue (p^k) d)%23=0) :
    HasMH 23 (4*p^k) := by
  classical
  let F := GaloisField p k
  let : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F=p^k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k hk
  have hchar : ringChar F=p := ringChar.eq F p
  simpa [hc] using of_words (F:=F) (by rwa [hchar]) (by rwa [hc]) a b c d (by rwa [hc])

/-! ## Periodic Golay pairs -/

/-- A pair of cyclic words with complementary integer autocorrelations gives
the two-circulant matrix of twice the length. -/
theorem of_golay {n : ℕ} [NeZero n] (a b : ℕ)
    (h : ∀ s : Fin n, s.val ≠ 0 → autocorr n a s + autocorr n b s = 0) : HasMH 23 (2*n) := by
  have signs (w : ℕ) : IsSign (maskWord (n:=n) (m:=23) w) := by
    intro x
    cases hw : w.testBit x.val <;> simp [maskWord,hw]
  have hp := construct_pair (signs a) (signs b) (by
    intro s hs
    simp only [corr_eq_score]
    have hz := congrArg (fun z : ℤ => (z : ZMod 23))
      (h s (fun e => hs (Fin.ext e)))
    simpa [autocorr] using hz)
  simpa using hp

/-- The published periodic Golay pair of length 58. -/
theorem order116 : HasMH 23 116 := by
  obtain ⟨a,b,h⟩ := HadamardGolayData.known 29 (by decide)
  have : NeZero (2*29) := ⟨by decide⟩
  exact of_golay a b h

/-- The published periodic Golay pair of length 202. -/
theorem order404 : HasMH 23 404 := by
  obtain ⟨a,b,h⟩ := HadamardGolayData.known 101 (by decide)
  have : NeZero (2*101) := ⟨by decide⟩
  exact of_golay a b h

/-- The published periodic Golay pair of length 226. -/
theorem order452 : HasMH 23 452 := by
  obtain ⟨a,b,h⟩ := HadamardGolayData.product_inputs 113 (by decide)
  have : NeZero (2*113) := ⟨by decide⟩
  exact of_golay a b h

/-! ## Two joined Goethals–Seidel arrays in packed form -/

/-- The sign word of the `k`th mask. -/
def signs {n : ℕ} (a : Fin 4 → ℕ) (k : Fin 4) : Fin n → ZMod 23 := maskWord (a k)

theorem isSign {n : ℕ} (a : Fin 4 → ℕ) (k : Fin 4) : IsSign (signs (n:=n) a k) := by
  intro t; unfold signs maskWord; split <;> simp

/-- At each nonzero shift the four autocorrelations sum to `−4v` modulo 23. -/
def valid (n v : ℕ) [NeZero n] (a : Fin 4 → ℕ) : Prop :=
  ∀ s : Fin n, s ≠ 0 → ((∑ k, autocorr n (a k) s) + 4*v) % 23 = 0

instance (n v : ℕ) [NeZero n] (a : Fin 4 → ℕ) : Decidable (valid n v a) :=
  inferInstanceAs (Decidable (∀ s : Fin n, s ≠ 0 → _))

theorem comp {n v : ℕ} [NeZero n] (a : Fin 4 → ℕ) (h : valid n v a) :
    compensates (signs (n:=n) a) v := by
  intro s hs
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mpr (Int.dvd_of_emod_eq_zero (h s hs))
  simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast, Int.cast_sum] at hh
  simp only [signs,corr_eq_score]
  simpa only [autocorr,neg_mul] using eq_neg_of_add_eq_zero_left hh

/-- The four-by-four sign matrix filling the rectangular blocks. -/
def connector : Matrix (Fin 4) (Fin 4) (ZMod 23) := rowTotals (fun _ => 1)

private theorem connector_ok : IsMH connector := by
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · decide +kernel

/-- Block row sums of the array, computed from population counts. -/
def totals (n : ℕ) (a : Fin 4 → ℕ) : Matrix (Fin 4) (Fin 4) (ZMod 23) :=
  rowTotals (fun k => (score n (a k) 0 : ZMod 23))

theorem sums_eq (n : ℕ) (a : Fin 4 → ℕ) (k : Fin 4) :
    (∑ t : Fin n, signs a k t) = (score n (a k) 0 : ZMod 23) := by
  simpa [signs,maskWord] using dot_eq_score 23 n (a k) 0

/-- The cross-block condition depends only on the eight signed row sums. -/
def compatible (u v : ℕ) (a b : Fin 4 → ℕ) : Prop :=
  ∀ i j, (∑ k, totals u a i k * connector j k) + (∑ k, connector i k * totals v b j k) = 0

instance (u v : ℕ) (a b : Fin 4 → ℕ) : Decidable (compatible u v a b) :=
  inferInstanceAs (Decidable (∀ _i _j : Fin 4, _))

/-- Two packed quadruples on cyclic groups of orders `u` and `v` give order `4(u+v)`. -/
theorem joined {u v : ℕ} [NeZero u] [NeZero v] (a b : Fin 4 → ℕ)
    (ha : valid u v a) (hb : valid v u b) (hc : compatible u v a b) :
    HasMH 23 (4*(u+v)) := by
  have h := HadamardJoinedArrays.construct (signs (n:=u) a) (signs (n:=v) b)
    (isSign a) (isSign b) (by simpa using comp a ha) (by simpa using comp b hb)
    connector connector_ok (by simpa only [compatible,totals,sums_eq] using hc)
  simpa using h

#print axioms core_step
#print axioms square24_step
#print axioms words_prime_power
#print axioms order116
#print axioms order404
#print axioms order452
#print axioms joined

end HadamardModTwentyThreeSteps
