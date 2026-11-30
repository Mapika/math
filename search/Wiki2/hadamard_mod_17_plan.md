# A 17-modular Hadamard matrix at every multiple of four

**Status.** New only in the finite range. Kline's Theorem C (21 November 2026) gives every sufficiently large multiple of four at each odd prime, and his Theorems A and B give all multiples of four at 7, 11 and 13. [Kline](https://doi.org/10.5281/zenodo.24421216)

**Statement.** For every $n$ divisible by four there is an $n\times n$ matrix $H$ with entries $\pm1$ and $HH^{\mathsf T}\equiv nI \pmod{17}$. Lean: `HadamardModSeventeen.integer_matrix` in [the main file](../../Unsolved/Papers/HadamardModSeventeen.lean). The proof uses no census of ordinary Hadamard orders. Every matrix that is not produced by a proved construction is an explicit bit pattern checked in the Lean kernel.

Files: [plan and exact check](hadamard_mod_17_plan.py) · [seed search](hadamard_mod_17_search.py) · [seed data](hadamard_mod_17_seeds.py) · [steps](../../Unsolved/Papers/HadamardModSeventeenSteps.lean) · [seeds](../../Unsolved/Papers/HadamardModSeventeenSeeds.lean) · [table](../../Unsolved/Papers/HadamardModSeventeenTable.lean)

## Steps

Write MH$(n)$ for the existence of such a matrix of order $n$. All steps rest on Kuperberg's extension: if MH$(t)$ holds and $S$ is a sign matrix of order $v\equiv1$ with row sums $1$ and distinct-row products $1-t$ modulo 17, then MH$(t+v-1)$ holds. [Kuperberg](https://arxiv.org/abs/1409.0148) The extension lemma is due to Lee and Szöllősi (Lemma 3.6 of *Hadamard matrices modulo 5*) and was used repeatedly by Kuperberg; Kline states the general sign-block form in §2.1 of his paper. The skew-core block used below is, up to negating rows, the block matrix of Kline's lemma "skew assembly" (21 November 2026): cores on the diagonal and a skew conference matrix off it. Kline calls such block forms classical and does not claim them as new. He remarks that his recipe may work for other small primes and that he had not tried primes beyond 13. [Lee and Szöllősi](https://arxiv.org/abs/1307.1981) · [Kline](https://doi.org/10.5281/zenodo.24421216)

| Residue of $n$ mod 17 | Block | Step |
|---:|---|---:|
| 0, 4 | $J$ and $J-2I$ directly | — |
| 1 | $J-2D$ for PG(4,4), parameters (341, 85, 21) | 340 |
| 13 | $J-2D$ for PG(2,16), parameters (273, 17, 1) | 272 |
| 2, 3, 5, 6, 7, 8 | skew-core block, $(p,q)$ = (35,35), (43,19), (47,55), (7,39), (3,23), (39,7) | 1224, 816, 2584, 272, 68, 272 |
| 9, 10, 11, 12 | $(p,q)$ = (15,59), (19,43), (63,27), (31,11) | 884, 816, 1700, 340 |
| 14, 15, 16 | $(p,q)$ = (55,47), (11,31), (59,15) | 2584, 340, 884 |

The skew-core block is $C\otimes J_q+I_p\otimes B$, where $C$ is the zero-diagonal core of an ordinary skew Hadamard matrix of order $p+1$ and $B$ is the negated core of a 17-modular matrix of order $q+1$, with $pq\equiv1$. It applies to orders congruent to $q+1$ and has step $pq-1$. In the table $p\equiv3$ and $q+1\equiv0$ modulo four, so each step is divisible by four. The skew matrices of order at most 128 are formalized. [Skew-core step](../../Unsolved/Papers/HadamardRealCoreExtension.lean) · [Skew orders to 128](../../Unsolved/Papers/HadamardSmallSkew.lean)

Residues 5 and 14 have the largest step. Within this family, with $p\equiv3$ and $q+1\equiv0$ modulo four, a skew core needs $p\equiv13$ or $p\equiv4$ modulo 17, so $p\ge47$ or $p\ge55$, and the inner order is at least 56 or 48. We found no smaller block for these two residues.

Every step is at most 2584 and preserves divisibility by four. Induction on $n$ therefore reduces the theorem to the 646 orders $4,8,\dots,2584$.

## The finite range

Each of the 646 orders, and 41 auxiliary orders that are not multiples of four, gets one rule in a table. Lean evaluates the side conditions of the whole table in the kernel.

| Rule | Orders among the 646 |
|---|---:|
| residue 0 or 4 | 76 |
| Paley type I, $p^k+1$ | 168 |
| Paley type II, $2(p^k+1)$ | 81 |
| tensor product of two smaller orders | 225 |
| skew-core step from smaller orders, $p\le127$ | 47 |
| PG(2,16) or PG(4,4) step | 12 |
| four elementary words on a field of order $q\equiv3 \pmod 4$ | 11 |
| seed | 26 |

The elementary words are a constant word, a word with one negative sign and the Paley word. Their periodic autocorrelations away from zero are $q$, $q-4$ and $-1$. A Goethals–Seidel array of four of them is 17-modular when the four values sum to zero modulo 17. This covers orders 92, 188, 428, 652, 1004, 1244, 1372, 1388, 1916, 2092 and 2284.

## Seeds

Orders 116 and 452 are ordinary Hadamard matrices: the two-circulant arrays of the published periodic Golay pairs of lengths 58 and 226, already certified in the repository. [Lumsden, Kotsireas and Bright](https://doi.org/10.5281/zenodo.12792345) · [Đoković and Kotsireas, §3.6](https://arxiv.org/abs/1310.5773) · [Lean data](../../Unsolved/Papers/HadamardGolayData.lean)

The other 24 seeds are new and are orthogonal only modulo 17.

* Nineteen are Goethals–Seidel arrays of four cyclic words of length $n/4$ whose periodic autocorrelations sum to a multiple of 17 at each nonzero shift: 156, 260, 268, 292, 436, 532, 604, 876, 932, 940, 980, 1212, 1340, 1612, 1892, 2156, 2164, 2300, 2572.
* Five join two Goethals–Seidel arrays over cyclic groups of orders $u$ and $v$ with a four-by-four connector, giving order $4(u+v)$: 236 = 4(58+1), 324 = 4(80+1), 668 = 4(154+13), 1076 = 4(268+1), 2564 = 4(622+19). The words on $\mathbb Z_u$ have autocorrelation sum $-4v$, those on $\mathbb Z_v$ have sum $-4u$, and the block row sums satisfy a four-by-four identity. With $v=1$ this is the Goethals–Seidel array with a border of width four, read modulo 17. The join of two nontrivial groups is the repository's extension. [Bordered array, Egan et al., Theorem 5](https://arxiv.org/html/2610.27175v2#S2) · [Lean construction](../../Unsolved/Papers/HadamardJoinedArrays.lean)

**How they were found.** Take the words on the large group constant on the orbits of a subgroup $H$ of the multiplier group. The autocorrelation sum is then constant on $H$-orbits of shifts, and on $s$ and $-s$, so only a few conditions modulo 17 remain. A meet in the middle over pairs of words solves them. The search is exhaustive when there are few orbits and otherwise samples words with a fixed generator seed. For the five joined seeds the quarter orders 59, 81, 167, 269 and 641 have too little multiplier symmetry: at 59 and 167 the only proper subgroups are the squares and $\{\pm1\}$. There the small side consists of elementary words (constant, singleton, quadratic character), and the row sums of the large side are matched to the connector identity inside the meet in the middle. The complete search takes about ten seconds on 24 cores.

**Checks.** `hadamard_mod_17_plan.py` verifies every seed by exact integer autocorrelations. With `--dense` it also builds each full matrix and checks every Gram entry. Lean recomputes all autocorrelations and cross products by `decide +kernel`.

## What is not covered

The result concerns modulus 17 only. It says nothing about ordinary Hadamard matrices at the seed orders, and nothing about orders that are not multiples of four. The earlier certificate for 17, 19 and 23 took its base orders from the census of ordinary Hadamard orders; that input is not used here, and we did not check it. [Earlier certificate](hadamard_small_prime_cover.md)

## Independent review

An internal reviewer (a separate agent, 27 November 2026) received the statement, the four Lean modules and the three scripts, without the discovery conversation, and was asked to falsify the claim. Verdict: holds with corrections. All corrections were to docstrings and credits and have been applied.

**Strongest objection to the theorem.** `lake build` only replayed cached object files, so it showed nothing about the current sources. Disposition: the reviewer re-elaborated all twenty modules of the import closure from source with `lake env lean`; each succeeded with axioms `propext`, `Classical.choice`, `Quot.sound`. The reviewer also restated the claim in a scratch file with no project definitions and closed it with `integer_matrix`, re-implemented the table check from the Lean data (no unjustified index among 0–2584), and rebuilt all 24 seed matrices from the masks in the Lean file with separate code, confirming every Gram entry modulo 17. None of the 24 is an ordinary Hadamard matrix.

**Strongest objection to the label.** The finite range at 17 might already follow from Kline's work or from this repository. Disposition: Kline's public record gives exact results only at 7, 11 and 13 and an asymptotic theorem at other odd primes; no other Lean theorem here gives modulus 17 at all multiples of four; the earlier in-repository argument is disclosed above. Remaining gap: the reviewer read Kline's record and README, not the paper, and ran one batch of search queries. Kline's threshold at 17 was not computed, so "finite range" means the orders below it.

**Corrections applied.** The joined construction was credited to §5.4 of the survey; the bordered array is its Theorem 5 and the two-group join is the repository's own. The sentence that the seeds are orthogonal only modulo 17 now excepts the two Golay matrices. The rule list now names the trivial orders 1 and 2. The remark about `of_field_singletons` now names the two patterns it covers. The skew matrices are credited to the published good-matrix words.

**Not verified by the review.** That the Golay masks agree with the cited sources; the full text of the survey; an external kernel re-check; `scripts/check.sh`.
