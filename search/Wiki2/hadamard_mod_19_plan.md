# A 19-modular Hadamard matrix at every multiple of four

**Status.** New only in the finite range. Kline's Theorem C (21 November 2026) gives every sufficiently large multiple of four at each odd prime, and his Theorems A and B give all multiples of four at 7, 11 and 13. [Kline](https://doi.org/10.5281/zenodo.24421216)

**Statement.** For every $n$ divisible by four there is an $n\times n$ matrix $H$ with entries $\pm1$ and $HH^{\mathsf T}\equiv nI \pmod{19}$. Lean: `HadamardModNineteen.integer_matrix` in [the main file](../../Unsolved/Papers/HadamardModNineteen.lean). The proof uses no census of ordinary Hadamard orders. Every matrix that is not produced by a proved construction is an explicit bit pattern checked in the Lean kernel.

Files: [plan and exact check](hadamard_mod_19_plan.py) · [seed search](hadamard_mod_19_search.py) · [seed data](hadamard_mod_19_seeds.py) · [steps](../../Unsolved/Papers/HadamardModNineteenSteps.lean) · [four-word seeds](../../Unsolved/Papers/HadamardModNineteenSeeds.lean) · [joined seeds](../../Unsolved/Papers/HadamardModNineteenJoined.lean) · [table](../../Unsolved/Papers/HadamardModNineteenTable.lean)

The method is that of the modulus-17 proof. [Modulus 17](hadamard_mod_17_plan.md)

## Steps

Write MH$(n)$ for the existence of such a matrix of order $n$. All steps rest on Kuperberg's extension: if MH$(t)$ holds and $S$ is a sign matrix of order $v\equiv1$ with row sums $1$ and distinct-row products $1-t$ modulo 19, then MH$(t+v-1)$ holds. [Kuperberg](https://arxiv.org/abs/1409.0148) The extension lemma is due to Lee and Szöllősi (Lemma 3.6 of *Hadamard matrices modulo 5*) and was used repeatedly by Kuperberg; Kline states the general sign-block form in §2.1 of his paper. The skew-core block used below is, up to negating rows, the block matrix of Kline's lemma "skew assembly" (21 November 2026): cores on the diagonal and a skew conference matrix off it. Kline calls such block forms classical and does not claim them as new. He remarks that his recipe may work for other small primes and that he had not tried primes beyond 13. [Lee and Szöllősi](https://arxiv.org/abs/1307.1981) · [Kline](https://doi.org/10.5281/zenodo.24421216)

| Residue of $n$ mod 19 | Block | Step |
|---:|---|---:|
| 0, 4 | $J$ and $J-2I$ directly | — |
| 1 | regular square of the Paley matrix of order 20 | 399, used four times: 1596 |
| 2, 3 | skew-core block, $(p,q)$ = (39,39), (67,59) | 1520, 3952 |
| 5, 6, 7, 8 | $(p,q)$ = (43,23), (23,43), (35,63), (11,7) | 988, 988, 2204, 76 |
| 9, 10, 11, 12 | $(p,q)$ = (31,27), (55,47), (59,67), (7,11) | 836, 2584, 3952, 76 |
| 13, 14, 15, 16 | $(p,q)$ = (27,31), (3,51), (15,71), (71,15) | 836, 152, 1064, 1064 |
| 17, 18 | $(p,q)$ = (63,35), (47,55) | 2204, 2584 |

The skew-core block is $C\otimes J_q+I_p\otimes B$, where $C$ is the zero-diagonal core of an ordinary skew Hadamard matrix of order $p+1$ and $B$ is the negated core of a 19-modular matrix of order $q+1$, with $pq\equiv1$. It applies to orders congruent to $q+1$ and has step $pq-1$. In the table $p\equiv3$ and $q+1\equiv0$ modulo four, so each step is divisible by four. The skew matrices of order at most 128 are formalized. [Skew-core step](../../Unsolved/Papers/HadamardRealCoreExtension.lean) · [Skew orders to 128](../../Unsolved/Papers/HadamardSmallSkew.lean)

The regular square of a Hadamard matrix of order 20 is a sign matrix of order 400 with row sums 20 and orthogonal rows. Since $20\equiv1$, it is an extension block for residue one without a change of sign. [Regular square](../../Unsolved/Papers/HadamardRegularSquare.lean)

Residues 3 and 11 have the largest step. Within the skew-core family they need $p\equiv10$ or $p\equiv2$ modulo 19 with $p\equiv3$ modulo four, so $p\ge67$ or $p\ge59$. The inner order must be 3 or 11 modulo 19. A 19-modular matrix of order below 38 in these classes (3, 22, 11, 30) would be an ordinary Hadamard matrix, which does not exist at these orders, and 41 is odd in a non-square class. So 60 and 68 are the smallest usable inner orders, apart from a possible order 49 whose step would be odd. We did not look for a block of another kind.

Every step is at most 3952 and preserves divisibility by four. Induction on $n$ therefore reduces the theorem to the 988 orders $4,8,\dots,3952$.

## The finite range

Each of the 988 orders, and 102 auxiliary orders that are not multiples of four, gets one rule in a table. Lean evaluates the side conditions of the whole table in the kernel.

| Rule | Orders among the 988 |
|---|---:|
| residue 0 or 4 | 104 |
| ordinary skew Hadamard matrix, order at most 128 | 29 |
| Paley type I, $p^k+1$ | 233 |
| Paley type II, $2(p^k+1)$ | 113 |
| tensor product of two smaller orders | 369 |
| skew-core step from smaller orders, $p\le127$ | 69 |
| regular-square step | 10 |
| PG(2,37) step, parameters (1407, 38, 1), residue 15, step 1406 | 2 |
| four elementary words on a field of order $q\equiv3 \pmod 4$ | 14 |
| seed | 45 |

The elementary words are a constant word, a word with one negative sign and the Paley word. Their periodic autocorrelations away from zero are $q$, $q-4$ and $-1$. A Goethals–Seidel array of four of them is 19-modular when the four values sum to zero modulo 19.

## Seeds

Orders 404 and 452 are ordinary Hadamard matrices: the two-circulant arrays of the published periodic Golay pairs of lengths 202 and 226, already certified in the repository. [Đoković and Kotsireas, §3.5 and §3.6](https://arxiv.org/abs/1310.5773) · [Lean data](../../Unsolved/Papers/HadamardGolayData.lean)

The other 43 seeds are new and are orthogonal only modulo 19: each has an off-diagonal Gram entry of absolute value at least 76.

* Thirty-six are Goethals–Seidel arrays of four cyclic words of length $n/4$ whose periodic autocorrelations sum to a multiple of 19 at each nonzero shift: 260, 292, 324, 372, 436, 476, 604, 652, 756, 932, 956, 980, 1036, 1100, 1276, 1340, 1492, 1508, 1556, 1588, 1652, 1732, 1740, 1804, 1892, 1948, 1964, 2036, 2108, 2164, 2492, 2652, 2796, 2948, 3708, 3860.
* Seven join two Goethals–Seidel arrays over cyclic groups of orders $u$ and $v$ with a four-by-four connector, giving order $4(u+v)$: 188 = 4(36+11), 428 = 4(106+1), 596 = 4(148+1), 668 = 4(138+29), 892 = 4(222+1), 1796 = 4(430+19), 2564 = 4(598+43). The words on $\mathbb Z_u$ have autocorrelation sum $-4v$, those on $\mathbb Z_v$ have sum $-4u$, and the block row sums satisfy a four-by-four identity. With $v=1$ this is the Goethals–Seidel array with a border of width four, read modulo 19. The join of two nontrivial groups is the repository's extension. [Bordered array, Egan et al., Theorem 5](https://arxiv.org/html/2610.27175v2#S2) · [Lean construction](../../Unsolved/Papers/HadamardJoinedArrays.lean)

**How they were found.** The search is the modulus-17 search with the modulus changed. The words on the large group are constant on the orbits of a subgroup of the multiplier group, which leaves a few autocorrelation conditions modulo 19, and a meet in the middle over pairs of words solves them. For the seven joined seeds no plain quadruple was found at the quarter orders 47, 107, 149, 167, 223, 449 and 641, all of them primes. There the small side consists of elementary words and the row sums of the large side are matched to the connector identity inside the meet in the middle. The size $v$ of the small group was found by trying splits in increasing order and is recorded in the script. For 641 the splits $v=1$ and $v=23$ gave nothing, the run at $v=13$ was not finished, and $v=43$ succeeded. The recorded search takes about two minutes on 43 cores.

**Checks.** `hadamard_mod_19_plan.py` verifies every seed by exact integer autocorrelations. With `--dense` it also builds each full matrix and checks every Gram entry. Lean recomputes all autocorrelations and cross products by `decide +kernel`.

## What is not covered

The result concerns modulus 19 only. It says nothing about ordinary Hadamard matrices at the seed orders, and nothing about orders that are not multiples of four. Kline's threshold at 19 was not computed, so "finite range" means the orders below it. The earlier certificate for 17, 19 and 23 took its base orders from the census of ordinary Hadamard orders; that input is not used here. [Earlier certificate](hadamard_small_prime_cover.md)

An internal independent review (a separate agent, 27 November 2026) could not falsify the theorem; its record, strongest objection and disposition are in the research register. [Review record](../../HADAMARD-REVIEW.md#targets-opened-on-the-evening-of-27-november-2026)
