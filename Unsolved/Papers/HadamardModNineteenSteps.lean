import Unsolved.Papers.HadamardProjectiveDesign
import Unsolved.Papers.HadamardModularSeeds
import Unsolved.Papers.HadamardJoinedArrays
import Unsolved.Papers.HadamardMaskCheck
import Unsolved.Papers.HadamardGolayData
import Unsolved.Papers.HadamardRegularSquare
import Mathlib.FieldTheory.Finite.GaloisField

/-!
STATUS: KNOWN

# Construction steps used at modulus nineteen

Nothing here is new mathematics. The file restates, for the residue ring
modulo 19, the steps of `HadamardModSeventeenSteps.lean`, and adds the regular
square of the Paley matrix of order 20. The finite induction in
`HadamardModNineteen.lean` calls them.

* `projective_step`: Kuperberg's signed-design extension
  (https://arxiv.org/abs/1409.0148) for the point–hyperplane design of
  `PG(d,F)`. With `v` points, `k` points on a hyperplane and `λ` on two,
  the matrix `J − 2D` has row sums `v − 2k` and distinct-row products
  `v − 4k + 4λ`. `plane_step` is `PG(2,37)` with parameters (1407, 38, 1)
  and adds 1406 to an order that is 15 modulo 19.
* `regular_step`: the regular square of the Paley matrix of order 20
  (`HadamardRegularSquare.lean`) is a sign matrix of order 400 with row sums
  20 and orthogonal rows. Since 20 is 1 modulo 19 it is an extension block
  without a change of sign, and adds 399 to an order that is 1 modulo 19.
* `of_words`: the Goethals–Seidel array of four elementary words on a finite
  field of order `q ≡ 3 (mod 4)`: a constant word (autocorrelation `q`), a
  word with a single negative sign (`q − 4`), or the Paley word (`−1`).
* `of_golay`: the two-circulant array of a periodic Golay pair, applied to
  the published pairs of lengths 202 and 226 already certified in
  `HadamardGolayData.lean` (Đoković and Kotsireas,
  https://arxiv.org/abs/1310.5773, §3.5 and §3.6).
* `joined`: packed-mask form of `HadamardJoinedArrays.construct` at
  modulus 19, following `HadamardJoinedMasks.lean` (which fixes modulus 128).
  With a second group of order one this is the Goethals–Seidel array with a
  border of width four, cited in `search/Wiki2/hadamard_small_prime_cover.md`
  as Theorem 5 of Egan, Kotsireas, London and Ó Catháin
  (https://arxiv.org/html/2610.27175v2#S2); the general join is
  `HadamardJoinedArrays.lean`.
-/

namespace HadamardModNineteenSteps

open HadamardModular HadamardProjectiveDesign HadamardGoethalsSeidel HadamardMaskCheck
open HadamardJoinedArrays
open scoped BigOperators

/-! ## Projective designs -/

/-- The signed point–hyperplane design of `PG(d,F)` as an extension block.
The three hypotheses say `k ≡ 0`, `v ≡ 1` and `v − 4k + 4λ ≡ −n` modulo 19. -/
theorem projective_step (F : Type*) [Field F] [Fintype F] (d : ℕ) {n : ℕ}
    (hk : ((pointsOfRank (Fintype.card F) d : ℕ) : ZMod 19) = 0)
    (hv : ((pointsOfRank (Fintype.card F) (d+1) : ℕ) : ZMod 19) = 1)
    (hl : 1 + 4 * ((pointsOfRank (Fintype.card F) (d-1) : ℕ) : ZMod 19) = -(n : ZMod 19))
    (h : HasMH 19 (n+1)) :
    HasMH 19 (n + pointsOfRank (Fintype.card F) (d+1)) := by
  classical
  let D := incidence F d (ZMod 19)
  let S := HadamardConferenceBlock.signed D
  have hcard : Fintype.card (Points F d) = pointsOfRank (Fintype.card F) (d+1) :=
    point_count F d
  have hv' : (Fintype.card (Points F d) : ZMod 19) = 1 := by rw [hcard]; exact hv
  obtain ⟨hbin,hrow,_,hpair⟩ := incidence_counts (F:=F) (d:=d) (ZMod 19)
  have row (i : Points F d) : ∑ j, D i j = 0 := (hrow i).trans hk
  have pair (i j : Points F d) (hne : i ≠ j) :
      ∑ u, D i u * D j u = ((pointsOfRank (Fintype.card F) (d-1) : ℕ) : ZMod 19) :=
    hpair i j hne
  rw [← hcard]
  apply extend_sign h S _ _ _ hv'
  · intro i j
    rcases hbin i j with h | h
    · left; simp [S,HadamardConferenceBlock.signed,D,h]
    · right; simp [S,HadamardConferenceBlock.signed,D,h]; ring
  · intro i
    simp [S,HadamardConferenceBlock.signed,Finset.sum_sub_distrib,← Finset.mul_sum,row,hv']
  · intro i j hij
    have term u : S i u * S j u = 4*(D i u*D j u) - 2*D i u - 2*D j u + 1 := by
      dsimp [S,HadamardConferenceBlock.signed]; ring
    simp only [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      pair i j hij,row,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,hv']
    linear_combination hl

/-- `PG(2,37)`: an order that is 15 modulo 19 grows by 1406. -/
theorem plane_step {n : ℕ} (hn : n%19=15) (h : HasMH 19 n) : HasMH 19 (n+1406) := by
  classical
  cases n with
  | zero => contradiction
  | succ k =>
    have : Fact (Nat.Prime 37) := ⟨by decide⟩
    let F := ZMod 37
    have hc : Fintype.card F=37 := ZMod.card 37
    have hk : (k:ZMod 19)=14 := (ZMod.natCast_eq_natCast_iff k 14 19).mpr (by
      change k%19=14%19; omega)
    have step := projective_step F 2 (n:=k)
      (by rw [hc]; decide) (by rw [hc]; decide) (by rw [hc,hk]; decide) h
    have e : pointsOfRank (Fintype.card F) (2+1)=1407 := by rw [hc]; decide
    rw [e] at step
    convert step using 1

/-! ## The regular square of the Paley matrix of order twenty -/

private theorem twenty : ((20:ℤ):ZMod 19)=1 := by decide

/-- An order that is 1 modulo 19 grows by 399. -/
theorem regular_step {n : ℕ} (hn : n%19=1) (h : HasMH 19 n) : HasMH 19 (n+399) := by
  classical
  cases n with
  | zero => contradiction
  | succ k =>
    have : Fact (Nat.Prime 19) := ⟨by decide⟩
    let H := HadamardRegularSquare.paleyMatrix (ZMod 19)
    have hs := HadamardRegularSquare.paleyMatrix_sign (ZMod 19)
    have hg := HadamardRegularSquare.paleyMatrix_gram (ZMod 19)
      (by rw [ZMod.ringChar_zmod_n]; decide) (by rw [ZMod.card])
    let B : Matrix (Option (ZMod 19) × Option (ZMod 19))
        (Option (ZMod 19) × Option (ZMod 19)) (ZMod 19) :=
      fun i t => ((HadamardRegularSquare.regularSquare H i t : ℤ) : ZMod 19)
    have hk : (k:ZMod 19)=0 := (ZMod.natCast_eq_zero_iff k 19).mpr (by omega)
    have hcard : Fintype.card (Option (ZMod 19))=20 := by
      simp only [Fintype.card_option,ZMod.card]
    have step := extend_sign h B
      (by
        intro i j
        rcases HadamardRegularSquare.regularSquare_sign H hs i j with he | he
        · left; simp [B,he]
        · right; simp [B,he])
      (by
        intro i
        simp only [B,← Int.cast_sum,HadamardRegularSquare.regularSquare_row H hs hg,hcard]
        exact_mod_cast twenty)
      (by
        intro i j hij
        simp only [B,← Int.cast_mul,← Int.cast_sum,
          HadamardRegularSquare.regularSquare_gram H hs hg,if_neg hij,hk]
        simp)
      (by simp only [Fintype.card_prod,hcard]; decide)
    simp only [Fintype.card_prod,hcard] at step
    convert step using 1

/-! ## Four elementary words on a finite field -/

section Words

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Code 0 is the constant word, code 1 has one negative sign at zero, and
every other code is the Paley word. -/
def word (code : ℕ) (x : F) : ZMod 19 :=
  if code=0 then 1 else if code=1 then (if x=0 then -1 else 1)
  else (HadamardModSeven.Paley.signSequence x : ℤ)

/-- The common nonzero autocorrelation of a word, as a residue modulo 19. -/
def wordValue (q code : ℕ) : ℕ := if code=0 then q else if code=1 then q+15 else 18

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
    corr (fun x : F => if x=0 then (-1:ZMod 19) else 1) (fun x => if x=0 then -1 else 1) s =
      (Fintype.card F:ZMod 19)-4 := by
  have entry (t : F) : (if t=0 then (-1:ZMod 19) else 1) * (if t+s=0 then -1 else 1) =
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
    corr (word code) (word code) s = (wordValue (Fintype.card F) code : ZMod 19) := by
  by_cases h0 : code=0
  · simp [corr,word,wordValue,h0]
  by_cases h1 : code=1
  · have h := single_corr s hs
    have e : (15:ZMod 19) = -4 := by decide
    have hw : word (F:=F) code = fun x => if x=0 then (-1:ZMod 19) else 1 := by
      funext x; simp [word,h1]
    rw [hw,h]
    simp only [wordValue,h1,one_ne_zero,if_false,if_true,Nat.cast_add,Nat.cast_ofNat]
    rw [e]; ring
  · have hp := HadamardModSeven.Paley.sign_correlation ho h4 0 (-s)
      (by simpa using hs : (0:F) ≠ -s)
    have hw : word (F:=F) code =
        fun x => ((HadamardModSeven.Paley.signSequence x : ℤ) : ZMod 19) := by
      funext x; simp [word,h0,h1]
    have hc : corr (word (F:=F) code) (word code) s = -1 := by
      rw [hw]
      simpa [corr,← Int.cast_mul,← Int.cast_sum] using
        congrArg (fun z : ℤ => (z : ZMod 19)) hp
    rw [hc]
    simp only [wordValue,h0,h1,if_false]
    decide

/-- The Goethals–Seidel array of four elementary words. -/
theorem of_words (ho : ringChar F ≠ 2) (h4 : Fintype.card F%4=3) (a b c d : ℕ)
    (h : (wordValue (Fintype.card F) a + wordValue (Fintype.card F) b +
      wordValue (Fintype.card F) c + wordValue (Fintype.card F) d)%19=0) :
    HasMH 19 (4*Fintype.card F) := by
  apply construct (word_sign a) (word_sign b) (word_sign c) (word_sign d)
  intro s hs
  rw [word_corr ho h4 a s hs,word_corr ho h4 b s hs,word_corr ho h4 c s hs,
    word_corr ho h4 d s hs]
  have hz := (ZMod.natCast_eq_zero_iff _ 19).mpr (Nat.dvd_of_mod_eq_zero h)
  simpa only [Nat.cast_add] using hz

end Words

/-- Four elementary words on the field of order `p^k`. -/
theorem words_prime_power (p k : ℕ) [Fact p.Prime] (hp : p≠2) (hk : k≠0) (h4 : p^k%4=3)
    (a b c d : ℕ)
    (h : (wordValue (p^k) a + wordValue (p^k) b + wordValue (p^k) c + wordValue (p^k) d)%19=0) :
    HasMH 19 (4*p^k) := by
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
    (h : ∀ s : Fin n, s.val ≠ 0 → autocorr n a s + autocorr n b s = 0) : HasMH 19 (2*n) := by
  have signs (w : ℕ) : IsSign (maskWord (n:=n) (m:=19) w) := by
    intro x
    cases hw : w.testBit x.val <;> simp [maskWord,hw]
  have hp := construct_pair (signs a) (signs b) (by
    intro s hs
    simp only [corr_eq_score]
    have hz := congrArg (fun z : ℤ => (z : ZMod 19))
      (h s (fun e => hs (Fin.ext e)))
    simpa [autocorr] using hz)
  simpa using hp

/-- The published periodic Golay pair of length 202. -/
theorem order404 : HasMH 19 404 := by
  obtain ⟨a,b,h⟩ := HadamardGolayData.known 101 (by decide)
  have : NeZero (2*101) := ⟨by decide⟩
  exact of_golay a b h

/-- The published periodic Golay pair of length 226. -/
theorem order452 : HasMH 19 452 := by
  obtain ⟨a,b,h⟩ := HadamardGolayData.product_inputs 113 (by decide)
  have : NeZero (2*113) := ⟨by decide⟩
  exact of_golay a b h

/-! ## Two joined Goethals–Seidel arrays in packed form -/

/-- The sign word of the `k`th mask. -/
def signs {n : ℕ} (a : Fin 4 → ℕ) (k : Fin 4) : Fin n → ZMod 19 := maskWord (a k)

theorem isSign {n : ℕ} (a : Fin 4 → ℕ) (k : Fin 4) : IsSign (signs (n:=n) a k) := by
  intro t; unfold signs maskWord; split <;> simp

/-- At each nonzero shift the four autocorrelations sum to `−4v` modulo 19. -/
def valid (n v : ℕ) [NeZero n] (a : Fin 4 → ℕ) : Prop :=
  ∀ s : Fin n, s ≠ 0 → ((∑ k, autocorr n (a k) s) + 4*v) % 19 = 0

instance (n v : ℕ) [NeZero n] (a : Fin 4 → ℕ) : Decidable (valid n v a) :=
  inferInstanceAs (Decidable (∀ s : Fin n, s ≠ 0 → _))

theorem comp {n v : ℕ} [NeZero n] (a : Fin 4 → ℕ) (h : valid n v a) :
    compensates (signs (n:=n) a) v := by
  intro s hs
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).mpr (Int.dvd_of_emod_eq_zero (h s hs))
  simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast, Int.cast_sum] at hh
  simp only [signs,corr_eq_score]
  simpa only [autocorr,neg_mul] using eq_neg_of_add_eq_zero_left hh

/-- The four-by-four sign matrix filling the rectangular blocks. -/
def connector : Matrix (Fin 4) (Fin 4) (ZMod 19) := rowTotals (fun _ => 1)

private theorem connector_ok : IsMH connector := by
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · decide +kernel

/-- Block row sums of the array, computed from population counts. -/
def totals (n : ℕ) (a : Fin 4 → ℕ) : Matrix (Fin 4) (Fin 4) (ZMod 19) :=
  rowTotals (fun k => (score n (a k) 0 : ZMod 19))

theorem sums_eq (n : ℕ) (a : Fin 4 → ℕ) (k : Fin 4) :
    (∑ t : Fin n, signs a k t) = (score n (a k) 0 : ZMod 19) := by
  simpa [signs,maskWord] using dot_eq_score 19 n (a k) 0

/-- The cross-block condition depends only on the eight signed row sums. -/
def compatible (u v : ℕ) (a b : Fin 4 → ℕ) : Prop :=
  ∀ i j, (∑ k, totals u a i k * connector j k) + (∑ k, connector i k * totals v b j k) = 0

instance (u v : ℕ) (a b : Fin 4 → ℕ) : Decidable (compatible u v a b) :=
  inferInstanceAs (Decidable (∀ _i _j : Fin 4, _))

/-- Two packed quadruples on cyclic groups of orders `u` and `v` give order `4(u+v)`. -/
theorem joined {u v : ℕ} [NeZero u] [NeZero v] (a b : Fin 4 → ℕ)
    (ha : valid u v a) (hb : valid v u b) (hc : compatible u v a b) :
    HasMH 19 (4*(u+v)) := by
  have h := HadamardJoinedArrays.construct (signs (n:=u) a) (signs (n:=v) b)
    (isSign a) (isSign b) (by simpa using comp a ha) (by simpa using comp b hb)
    connector connector_ok (by simpa only [compatible,totals,sums_eq] using hc)
  simpa using h

#print axioms plane_step
#print axioms regular_step
#print axioms words_prime_power
#print axioms order404
#print axioms order452
#print axioms joined

end HadamardModNineteenSteps
