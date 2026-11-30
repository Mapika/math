import Unsolved.Papers.HadamardModTwentyThreeSeeds
import Unsolved.Papers.HadamardModTwentyThreeTable
import Unsolved.Papers.HadamardRealCoreExtension
import Unsolved.Papers.HadamardSmallSkew
import Unsolved.Papers.HadamardPaleyTwo
import Unsolved.Papers.HadamardModularSeeds
import Mathlib.FieldTheory.Finite.GaloisField

/-!
STATUS: NEW (finite range only — Kline's Theorem C, 21 November 2026, gives every sufficiently large multiple of four at each odd prime; https://doi.org/10.5281/zenodo.24421216)

# A 23-modular Hadamard matrix at every multiple of four

**Source.** The existence question for `m`-modular Hadamard matrices at
every order divisible by four, surveyed by Egan, Kotsireas, London and
Ó Catháin (https://arxiv.org/html/2610.27175v2#S5.SS4), here at `m = 23`.

**Statement.** For every `n` divisible by four there is an `n × n` integer
matrix with entries `±1` whose Gram matrix is congruent to `n·I` entrywise
modulo 23 (`integer_matrix`, in the shape of
`HadamardModSeventeen.integer_matrix`; `all_multiples_of_four` is the
residue-ring form). Kline's Theorems A and B prove the same statement at
moduli 7, 11 and 13, and his Theorem C proves it at every odd prime for all
sufficiently large multiples of four. What is added here is the finite range
at 23, with no input taken from a census of ordinary Hadamard orders. The
classical Hadamard conjecture is not touched: apart from three published
ordinary matrices, the seed matrices below were found and checked only
modulo 23.

**Induction (`of_initial_orders`).** Let `n > 4784` be a multiple of four and
`r = n mod 23`.

* `r = 0, 4`: the all-ones matrix `J` and `J − 2I`.
* `r = 1`: the regular square of the Paley matrix of order 24, a sign matrix
  of order 576 with row sums 24 and orthogonal rows, turns order `t ≡ 1` into
  order `t + 575` (`HadamardModTwentyThreeSteps.square24_step`). Four
  applications give the step 2300; the three intermediate orders are not
  multiples of four.
* `r = 2`: the skew-core step with the skew matrix of order 48 and the
  matrix of order 2 turns order `t ≡ 2` into order `t + 46`. Two applications
  give the step 92.
* The other nineteen residues: an ordinary skew Hadamard matrix of order
  `p+1` and a 23-modular matrix of order `q+1` with `pq ≡ 1 (mod 23)` turn
  order `t ≡ q+1` into order `t + pq − 1`
  (`HadamardRealCoreExtension.step`). The pairs `(p,q)` are
  (35,71), (75,27), (83,51), (27,75), (79,7), (3,31), (87,55), (7,79),
  (67,11), (71,35), (39,59), (51,83), (43,15), (59,39), (19,63), (55,87),
  (63,19), (15,43), (11,67) for
  `r` = 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22.
  The skew matrices of order at most 128 are those of
  `HadamardSmallSkew.lean`, which certifies the published good-matrix words
  tabulated in SageMath and credited there to G. Szekeres (1988), together
  with skew doubling.

Each step is at most 4784 and divisible by four, so everything reduces to the
1196 orders 4, 8, …, 4784. The largest step, at residues 10 and 19, is the
least one in this family: the skew order is fixed modulo 92 by the residue,
and so is an inner order divisible by four. The extension lemma is due to Lee and Szöllősi (*Hadamard matrices modulo 5*,
Lemma 3.6, https://arxiv.org/abs/1307.1981) and was used repeatedly by
Kuperberg (https://arxiv.org/abs/1409.0148, Lemmas 3.5 and 4.4). The skew-core
block is, up to negating rows, the block matrix of Kline's lemma "skew
assembly" (cores on the diagonal, a skew conference matrix off it); Kline
calls such block forms classical and does not claim them as new. He also
remarks that his recipe may work for other small primes and that he had not
tried primes beyond 13. The same residue steps,
with ordinary inner matrices and with residues 8 and 16 treated by doubling,
are those of `search/Wiki2/hadamard_small_prime_cover.py`.

**Finite range (`of_seed_orders`).** The table in
`HadamardModTwentyThreeTable.lean` assigns one rule to each of these orders
and to the auxiliary orders that are not multiples of four. The rules are:
the trivial order 2 (auxiliary only); residue 0 or 4; Paley type I
and II at prime powers; the tensor product of two smaller orders; the
regular-square step; the skew-core step with `p ≤ 127`; and the
Goethals–Seidel array of four elementary words (constant, single negative
sign, Paley) on a field of order three modulo four. The kernel checks the
side conditions of all 4785 table lookups (`checked_rows`). The orders that
no rule derives from smaller ones are the seeds; there are 83.

**Seeds.** Orders 116, 404 and 452 are the two-circulant matrices of the
published periodic Golay pairs of lengths 58 (Lumsden, Kotsireas and Bright,
https://doi.org/10.5281/zenodo.12792345), 202 and 226 (Đoković and Kotsireas,
https://arxiv.org/abs/1310.5773, §§3.5 and 3.6), already certified over the
integers in `HadamardGolayData.lean`. The other 80, in
`HadamardModTwentyThreeSeeds.lean`, are new matrices for this proof:

* 65 are Goethals–Seidel arrays of four cyclic words of length `n/4` whose
  periodic autocorrelations sum to a multiple of 23;
* 15 (orders 236, 412, 428, 668, 716, 772, 1076, 1268, 1372, 1436, 1772,
  1916, 2572, 4412, 4748) are two Goethals–Seidel arrays over cyclic groups
  joined by a four-by-four connector (`HadamardJoinedArrays.construct`).
  With a second group of order one (orders 412, 716 and 4412) this is the
  Goethals–Seidel array with a border of width four, read modulo 23;
  `search/Wiki2/hadamard_small_prime_cover.md` cites it as Theorem 5 of
  Egan, Kotsireas, London and Ó Catháin
  (https://arxiv.org/html/2610.27175v2#S2), and already used it at order
  4412 with different words. The join of two nontrivial groups is this
  repository's extension of it.

They were found by `search/Wiki2/hadamard_mod_23_search.py`, the method of
the modulus-17 proof: the words are taken constant on the orbits of a group
of multipliers, which leaves a few autocorrelation conditions, and a meet in
the middle over pairs of words solves these modulo 23. The search supplies
only the bits. Lean recomputes every autocorrelation and every cross product
by `decide +kernel`. The published data used anywhere in the proof are the
three Golay pairs and the good-matrix words behind the skew matrices. The 80
new seeds are not claimed to be ordinary Hadamard matrices.

**Reproduction.** `search/Wiki2/hadamard_mod_23_plan.py` rebuilds the table,
checks all side conditions and all seeds with exact integers (with `--dense`
also every full Gram matrix), and regenerates the two data modules.

**Literature check.** The prior-art record is the entry "Modulus 17 at every
multiple of four, in Lean" in TARGETS.md, which names 19 and 23 as the
follow-up targets: Kline's release above is the closest public result found,
exact at 7, 11 and 13 and asymptotic at 23. The earlier
argument in this repository, `search/Wiki2/hadamard_small_prime_cover.md`,
already claimed the statement at 23 but took 426 base orders from the census
of ordinary Hadamard orders; the proof here does not use that census. "Finite
range" means the orders below Kline's threshold at 23, which we did not
compute. The statements of Kline's Theorems A to C, his lemma "skew assembly"
and his closing remarks were read in the paper source. The written argument
is `search/Wiki2/hadamard_mod_23_plan.md`; the independent review and its
strongest objection are recorded in TARGETS.md.
-/

namespace HadamardModTwentyThree
open HadamardModular HadamardRealCoreExtension HadamardModTwentyThreeTable
open HadamardModTwentyThreeSteps

private theorem skew (p : ℕ) (h4 : p%4=3) (hp : p≤127) : HasSkewHadamard (p+1) :=
  HadamardSmallSkew.exists_of_four_dvd (p+1) (by omega) (by omega) (by omega)

private theorem two : HasMH 23 2 := by
  let H : Matrix (Fin 2) (Fin 2) (ZMod 23) := !![1,1;1,-1]
  refine ⟨H, ?_, by decide +kernel⟩
  intro i j; fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Reduction of all orders to the explicit initial interval. -/
theorem of_initial_orders (small : ∀ s : ℕ, s≤4784 → 4∣s → HasMH 23 s)
    (n : ℕ) (hn : 4∣n) : HasMH 23 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 4784
    · exact small n hsmall hn
    have advance (p q : ℕ) (hp4 : p%4=3) (hp : p≤127)
        (hq : q+1≤4784) (hq4 : 4∣q+1) (hd : p*q≤4785) (hp1 : 1<p*q)
        (hd4 : (p*q)%4=1) (hpair : (p*q)%23=1)
        (hr : n%23=(q+1)%23) : HasMH 23 n := by
      have hseed : HasMH 23 (n+1-p*q) := ih _ (by omega) (by omega)
      have h := core_step (skew p hp4 hp) (small _ hq hq4) hpair (by omega) (by omega) hseed
      convert h using 1; omega
    have hres := Nat.mod_lt n (by decide : 0<23)
    generalize hr : n%23=r at hres
    interval_cases r
    · exact base_zero _ ((ZMod.natCast_eq_zero_iff ..).mpr (by omega))
    · have h0 : HasMH 23 (n-2300) := ih _ (by omega) (by omega)
      have h1 := square24_step (by omega) h0
      have h2 := square24_step (by omega) h1
      have h3 := square24_step (by omega) h2
      have h4 := square24_step (by omega) h3
      convert h4 using 1; omega
    · have h0 : HasMH 23 (n-92) := ih _ (by omega) (by omega)
      have h1 := core_step (p:=47) (q:=1) (skew 47 (by decide) (by decide)) two
        (by decide) (by omega) (by omega) h0
      have h2 := core_step (p:=47) (q:=1) (skew 47 (by decide) (by decide)) two
        (by decide) (by omega) (by omega) h1
      convert h2 using 1; omega
    · exact advance 35 71 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hr
    · exact base_four _ ((ZMod.natCast_eq_natCast_iff n 4 23).mpr hr)
    · exact advance 75 27 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hr
    · exact advance 83 51 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hr
    · exact advance 27 75 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hr
    · exact advance 79 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hr
    · exact advance 3 31 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hr
    · exact advance 87 55 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hr
    · exact advance 7 79 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hr
    · exact advance 67 11 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hr
    · exact advance 71 35 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hr
    · exact advance 39 59 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hr
    · exact advance 51 83 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hr
    · exact advance 43 15 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hr
    · exact advance 59 39 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hr
    · exact advance 19 63 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hr
    · exact advance 55 87 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hr
    · exact advance 63 19 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hr
    · exact advance 15 43 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hr
    · exact advance 11 67 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hr

private def auxiliary (n : ℕ) : Rule :=
  ((auxiliaryRows.find? (fun row => row.1 == n)).map Prod.snd).getD .absent

private def rule (n : ℕ) : Rule :=
  if n%4=0 then rows[n/4]?.getD .absent else auxiliary n

private def prior (a n : ℕ) : Prop := a<n ∧ rule a ≠ .absent

private instance (a n : ℕ) : Decidable (prior a n) := inferInstanceAs (Decidable (_ ∧ _))

/-- A bounded trial-division certificate suffices for every listed field characteristic. -/
private def checkedPrime (p : ℕ) : Prop := 2≤p ∧ p<4900 ∧
  (List.range 70).all (fun d => decide (d<2 ∨ p<d*d ∨ p%d≠0))

private instance (p : ℕ) : Decidable (checkedPrime p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem prime_checked {p : ℕ} (h : checkedPrime p) : p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hs hdp
  have hl : p.sqrt < 70 := Nat.sqrt_lt.mpr h.2.1
  have htest := List.all_eq_true.mp h.2.2 d (List.mem_range.mpr (hs.trans_lt hl))
  have he := ((of_decide_eq_true htest).resolve_left (by omega)).resolve_left
    (not_lt_of_ge (Nat.le_sqrt.mp hs))
  exact he (Nat.mod_eq_zero_of_dvd hdp)

/-- The side conditions under which a rule derives order `n`. -/
private def justified (n : ℕ) : Rule → Prop
  | .absent => ¬4∣n
  | .zero => n%23=0
  | .four => n%23=4
  | .one => n=1
  | .two => n=2
  | .seed => n ∈ seedOrders
  | .paley p k => checkedPrime p ∧ p≠2 ∧ k≠0 ∧ p^k%4=3 ∧ n=p^k+1
  | .paleyII p k => checkedPrime p ∧ p≠2 ∧ k≠0 ∧ p^k%4=1 ∧ n=2*(p^k+1)
  | .tensor a b => prior a n ∧ prior b n ∧ n=a*b
  | .square t => prior t n ∧ t%23=1 ∧ n=t+575
  | .block p q t => p%4=3 ∧ p≤127 ∧ prior (q+1) n ∧ prior t n ∧
      0<t ∧ t%23=(q+1)%23 ∧ (p*q)%23=1 ∧ n=t-1+p*q
  | .words p k a b c d => checkedPrime p ∧ p≠2 ∧ k≠0 ∧ p^k%4=3 ∧
      (wordValue (p^k) a + wordValue (p^k) b + wordValue (p^k) c + wordValue (p^k) d)%23=0 ∧
      n=4*p^k

private instance (n : ℕ) (r : Rule) : Decidable (justified n r) := by
  cases r <;> unfold justified <;> infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_rows :
    (List.range 4785).all (fun j => decide (justified j (rule j))) = true := by
  decide +kernel

private theorem all_rows_justified (j : Fin 4785) : justified j (rule j) :=
  of_decide_eq_true (List.all_eq_true.mp checked_rows _ (List.mem_range.mpr j.isLt))

private theorem paleyI (p k : ℕ) (hp : p.Prime) (h2 : p≠2) (hk : k≠0) (h4 : p^k%4=3) :
    HasMH 23 (p^k+1) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F=p^k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k hk
  obtain ⟨H,h⟩ : HasSkewHadamard (p^k+1) := by
    simpa [hc] using paley_skew F (by rwa [ringChar.eq F p]) (by rwa [hc])
  refine ⟨fun i j => (H i j : ZMod 23), ?_, ?_⟩
  · intro i j; rcases h.sign i j with he|he <;> simp [he]
  · intro i j hij
    simp only [← Int.cast_mul, ← Int.cast_sum,h.orthogonal i j hij,Int.cast_zero]

private theorem make_row (n : ℕ) (le : n≤4784) (hr : rule n ≠ .absent)
    (given : ∀ v ∈ seedOrders, HasMH 23 v) : HasMH 23 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have cert := all_rows_justified ⟨n,by omega⟩
    change justified n (rule n) at cert
    have usePrior (a : ℕ) (h : prior a n) : HasMH 23 a :=
      ih a h.1 (by have := h.1; omega) h.2
    cases he : rule n with
    | absent => exact (hr he).elim
    | zero =>
      rw [he] at cert
      exact base_zero _ ((ZMod.natCast_eq_zero_iff ..).mpr (Nat.dvd_of_mod_eq_zero cert))
    | four => rw [he] at cert; exact base_four _ ((ZMod.natCast_eq_natCast_iff n 4 23).mpr cert)
    | one =>
      rw [he] at cert; change n=1 at cert; subst n
      exact ⟨fun _ _ => 1,fun _ _ => Or.inl rfl,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    | two => rw [he] at cert; change n=2 at cert; exact cert ▸ two
    | seed => rw [he] at cert; exact given n cert
    | paley p k =>
      rw [he] at cert
      obtain ⟨hp,h2,hk,h4,rfl⟩ := cert
      exact paleyI p k (prime_checked hp) h2 hk h4
    | paleyII p k =>
      rw [he] at cert
      obtain ⟨hp,h2,hk,h4,rfl⟩ := cert
      let : Fact p.Prime := ⟨prime_checked hp⟩
      exact HadamardPaleyTwo.prime_power p k h2 hk h4
    | tensor a b =>
      rw [he] at cert
      obtain ⟨ha,hb,e⟩ := cert
      exact e ▸ tensor (usePrior a ha) (usePrior b hb)
    | square t =>
      rw [he] at cert
      obtain ⟨ht,hmod,e⟩ := cert
      exact e ▸ square24_step hmod (usePrior t ht)
    | block p q t =>
      rw [he] at cert
      obtain ⟨hp4,hp,hq,ht,ht0,htr,hprod,e⟩ := cert
      exact e ▸ core_step (skew p hp4 hp) (usePrior _ hq) hprod ht0 htr (usePrior t ht)
    | words p k a b c d =>
      rw [he] at cert
      obtain ⟨hp,h2,hk,h4,hsum,e⟩ := cert
      let : Fact p.Prime := ⟨prime_checked hp⟩
      exact e ▸ words_prime_power p k h2 hk h4 a b c d hsum

/-- A checked construction for every order given only the seed orders. -/
theorem of_seed_orders (given : ∀ v ∈ seedOrders, HasMH 23 v)
    (n : ℕ) (hn : 4∣n) : HasMH 23 n :=
  of_initial_orders (fun s hs hs4 => make_row s hs (fun h => by
    have hc := all_rows_justified ⟨s,by omega⟩
    change justified s (rule s) at hc
    rw [h] at hc
    exact hc hs4) given) n hn

private theorem seed_cover : seedOrders.all (fun n =>
    decide (n ∈ HadamardModTwentyThreeSeeds.orders ∨ n=116 ∨ n=404 ∨ n=452)) = true := by
  decide +kernel

/-- Every order divisible by four has a sign matrix with mutually
orthogonal rows modulo twenty-three. -/
theorem all_multiples_of_four (n : ℕ) (hn : 4∣n) : HasMH 23 n := by
  apply of_seed_orders _ n hn
  intro v hv
  rcases of_decide_eq_true (List.all_eq_true.mp seed_cover v hv) with h|rfl|rfl|rfl
  · exact HadamardModTwentyThreeSeeds.certified v h
  · exact order116
  · exact order404
  · exact order452

/-- The integer form. Every entry is a sign and the Gram matrix reduces
entrywise to nI modulo 23. -/
theorem integer_matrix (n : ℕ) (hn : 4 ∣ n) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, (H * H.transpose) i j ≡ (if i = j then (n : ℤ) else 0) [ZMOD 23] :=
  (hasMH_iff_integer 23 n).mp (all_multiples_of_four n hn)

#print axioms of_initial_orders
#print axioms of_seed_orders
#print axioms all_multiples_of_four
#print axioms integer_matrix

end HadamardModTwentyThree
