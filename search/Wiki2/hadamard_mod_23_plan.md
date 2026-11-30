# A 23-modular Hadamard matrix at every multiple of four

**Status.** New only in the finite range. Kline's Theorem C (21 November 2026) gives every sufficiently large multiple of four at each odd prime, and his Theorems A and B give all multiples of four at 7, 11 and 13. [Kline](https://doi.org/10.5281/zenodo.24421216)

**Statement.** For every $n$ divisible by four there is an $n\times n$ matrix $H$ with entries $\pm1$ and $HH^{\mathsf T}\equiv nI \pmod{23}$. Lean: `HadamardModTwentyThree.integer_matrix` in [the main file](../../Unsolved/Papers/HadamardModTwentyThree.lean). The proof uses no census of ordinary Hadamard orders. Every matrix that is not produced by a proved construction is an explicit bit pattern checked in the Lean kernel.

Files: [plan and exact check](hadamard_mod_23_plan.py) · [seed search](hadamard_mod_23_search.py) · [seed data](hadamard_mod_23_seeds.py) · [steps](../../Unsolved/Papers/HadamardModTwentyThreeSteps.lean) · [seeds](../../Unsolved/Papers/HadamardModTwentyThreeSeeds.lean) · [table](../../Unsolved/Papers/HadamardModTwentyThreeTable.lean)

The method is that of the modulus-17 proof. [Modulus 17](hadamard_mod_17_plan.md)

## Steps

Write MH$(n)$ for the existence of such a matrix of order $n$. All steps rest on Kuperberg's extension: if MH$(t)$ holds and $S$ is a sign matrix of order $v\equiv1$ with row sums $1$ and distinct-row products $1-t$ modulo 23, then MH$(t+v-1)$ holds. [Kuperberg](https://arxiv.org/abs/1409.0148) The extension lemma is due to Lee and Szöllősi (Lemma 3.6 of *Hadamard matrices modulo 5*) and was used repeatedly by Kuperberg; Kline states the general sign-block form in §2.1 of his paper. The skew-core block used below is, up to negating rows, the block matrix of Kline's lemma "skew assembly" (21 November 2026): cores on the diagonal and a skew conference matrix off it. Kline calls such block forms classical and does not claim them as new. He remarks that his recipe may work for other small primes and that he had not tried primes beyond 13. [Lee and Szöllősi](https://arxiv.org/abs/1307.1981) · [Kline](https://doi.org/10.5281/zenodo.24421216)

| Residue of $n$ mod 23 | Block | Step |
|---:|---|---:|
| 0, 4 | $J$ and $J-2I$ directly | — |
| 1 | regular square of the Paley matrix of order 24, order 576, applied four times | 4 · 575 = 2300 |
| 2 | skew-core block, $(p,q)=(47,1)$, applied twice | 2 · 46 = 92 |
| 3, 5, 6, 7 | skew-core block, $(p,q)$ = (35,71), (75,27), (83,51), (27,75) | 2484, 2024, 4232, 2024 |
| 8, 9, 10, 11 | $(p,q)$ = (79,7), (3,31), (87,55), (7,79) | 552, 92, 4784, 552 |
| 12, 13, 14, 15 | $(p,q)$ = (67,11), (71,35), (39,59), (51,83) | 736, 2484, 2300, 4232 |
| 16, 17, 18, 19 | $(p,q)$ = (43,15), (59,39), (19,63), (55,87) | 644, 2300, 1196, 4784 |
| 20, 21, 22 | $(p,q)$ = (63,19), (15,43), (11,67) | 1196, 644, 736 |

The skew-core block is $C\otimes J_q+I_p\otimes B$, where $C$ is the zero-diagonal core of an ordinary skew Hadamard matrix of order $p+1$ and $B$ is the negated core of a 23-modular matrix of order $q+1$, with $pq\equiv1$. It applies to orders congruent to $q+1$ and has step $pq-1$. Apart from residue 2, $p\equiv3$ and $q+1\equiv0$ modulo four, so the step is divisible by four. The skew matrices of order at most 128 are formalized. [Skew-core step](../../Unsolved/Papers/HadamardRealCoreExtension.lean) · [Skew orders to 128](../../Unsolved/Papers/HadamardSmallSkew.lean)

For residue 1 a skew-core block is impossible, since $q\equiv0$ contradicts $pq\equiv1$. If $H$ is a 23-modular matrix of order $t\equiv1$, the matrix with entries $H_{ab}H_{ac}H_{bd}H_{cd}$, indexed by pairs $(a,b)$ and $(c,d)$, has row sums $t\equiv1$ and orthogonal rows modulo 23. It is a block for residue 1 with step $t^2-1$. We take $t=24$, the Paley matrix of the field of order 23. The step 575 is odd, so four applications are needed and the three intermediate orders are not multiples of four. [Regular square](../../Unsolved/Papers/HadamardRegularSquare.lean)

For residue 2 the block with $(p,q)=(47,1)$ is the core of the skew matrix of order 48 with its diagonal set to $+1$. Its step 46 is applied twice.

Every step is at most 4784 and preserves divisibility by four. Induction on $n$ therefore reduces the theorem to the 1196 orders $4,8,\dots,4784$.

**Why the bound is 4784.** In the skew-core family the residue $r$ fixes $p$ modulo 92, because $p\equiv(r-1)^{-1}$ modulo 23 and $p\equiv3$ modulo 4. The table takes the least such $p$ and the least inner order $q+1\equiv r$ divisible by four. An inner order $m$ that is not a multiple of four gives a step that has to be applied twice ($m\equiv2$ modulo 4) or four times ($m$ odd). That is shorter only if $m\le46$ or $m\le23$. A 23-modular matrix of even order below 46 has inner products that are even, divisible by 23 and smaller than 46 in absolute value. They vanish, so the matrix is an ordinary Hadamard matrix and $m=2$, which is the block used at residue 2. A 23-modular matrix of odd order between 1 and 23 does not exist, because its inner products are odd and smaller than 23 in absolute value. Orders 23 and 46 have residue 0. So within this family the periods in the table are the least possible, and residues 10 and 19 give $87\cdot55-1=4784$. The same steps and the same bound appear in the repository's earlier certificate, with ordinary inner matrices and with residues 8 and 16 treated by doubling. [Earlier certificate](hadamard_small_prime_cover.md)

## The finite range

Each of the 1196 orders, and 98 auxiliary orders that are not multiples of four, gets one rule in a table. Lean evaluates the side conditions of the whole table in the kernel.

| Rule | Orders among the 1196 |
|---|---:|
| residue 0 or 4 | 104 |
| Paley type I, $p^k+1$ | 302 |
| Paley type II, $2(p^k+1)$ | 143 |
| tensor product of two smaller orders | 452 |
| skew-core step from smaller orders, $p\le127$ | 87 |
| regular-square step from a smaller order | 10 |
| four elementary words on a field of order $q\equiv3 \pmod 4$ | 15 |
| seed | 83 |

The elementary words are a constant word, a word with one negative sign and the Paley word. Their periodic autocorrelations away from zero are $q$, $q-4$ and $-1$. A Goethals–Seidel array of four of them is 23-modular when the four values sum to zero modulo 23. This covers orders 508, 764, 1132, 1244, 1676, 1852, 1964, 2092, 2588, 2956, 3148, 3436, 3884, 4076 and 4252.

The seed orders are exactly the multiples of four up to 4784 that none of the other rules derives from smaller orders, taken in increasing order. `hadamard_mod_23_plan.py` recomputes this list without the seed data and compares.

## Seeds

Orders 116, 404 and 452 are ordinary Hadamard matrices: the two-circulant arrays of the published periodic Golay pairs of lengths 58, 202 and 226, already certified in the repository. [Lumsden, Kotsireas and Bright](https://doi.org/10.5281/zenodo.12792345) · [Đoković and Kotsireas, §§3.5, 3.6](https://arxiv.org/abs/1310.5773) · [Lean data](../../Unsolved/Papers/HadamardGolayData.lean)

The other 80 seeds are new. None of them is an ordinary Hadamard matrix (`--dense` checks this).

* Sixty-five are Goethals–Seidel arrays of four cyclic words of length $n/4$ whose periodic autocorrelations sum to a multiple of 23 at each nonzero shift: 156, 172, 260, 268, 356, 436, 532, 596, 604, 612, 732, 852, 892, 940, 956, 980, 996, 1004, 1036, 1068, 1100, 1180, 1220, 1316, 1340, 1364, 1508, 1556, 1588, 1604, 1636, 1652, 1692, 1732, 1740, 1804, 1820, 1892, 1900, 1972, 2060, 2076, 2108, 2156, 2172, 2292, 2356, 2444, 2756, 2812, 2996, 3028, 3092, 3124, 3180, 3460, 3676, 3732, 3764, 3860, 3916, 4012, 4044, 4132, 4196.
* Fifteen join two Goethals–Seidel arrays over cyclic groups of orders $u$ and $v$ with a four-by-four connector, giving order $4(u+v)$: 236 = 4(36+23), 412 = 4(102+1), 428 = 4(88+19), 668 = 4(148+19), 716 = 4(178+1), 772 = 4(182+11), 1076 = 4(196+73), 1268 = 4(286+31), 1372 = 4(302+41), 1436 = 4(286+73), 1772 = 4(438+5), 1916 = 4(442+37), 2572 = 4(602+41), 4412 = 4(1102+1), 4748 = 4(856+331). The words on $\mathbb Z_u$ have autocorrelation sum $-4v$, those on $\mathbb Z_v$ have sum $-4u$, and the block row sums satisfy a four-by-four identity. With $v=1$ this is the Goethals–Seidel array with a border of width four, read modulo 23; the earlier certificate already used it at order 4412, with different words. The join of two nontrivial groups is the repository's extension. [Bordered array, Egan et al., Theorem 5](https://arxiv.org/html/2610.27175v2#S2) · [Lean construction](../../Unsolved/Papers/HadamardJoinedArrays.lean)

**How they were found.** Take the words on the large group constant on the orbits of a subgroup $H$ of the multiplier group. The autocorrelation sum is then constant on $H$-orbits of shifts, and on $s$ and $-s$, so only a few conditions modulo 23 remain. A meet in the middle over pairs of words solves them. The search is exhaustive when there are few orbits and otherwise samples words with a fixed generator seed. For the fifteen joined seeds the plain search finds nothing on $\mathbb Z_{n/4}$. A subgroup is admissible when it leaves at most 13 conditions and enough free signs. At the quarter orders 59, 107, 167, 179, 359, 479 and 1187 (primes $2\ell+1$ with $\ell$ prime) and at 1103, the only admissible subgroup is the group of squares, whose words are the elementary ones. At 193 there is none. At 103, 269, 317, 343, 443 and 643 the exhaustive or sampled search over the admissible subgroups finds no solution. There the small side consists of elementary words (constant, singleton, quadratic character), and the row sums of the large side are matched to the connector identity inside the meet in the middle. The split $u+v$ was found by trying $v=1,2,\dots$; the search script records the value used. With the recorded splits the complete search takes about ninety seconds on 24 cores, and a second run reproduced the stored seed data exactly.

**Checks.** `hadamard_mod_23_plan.py` verifies every seed by exact integer autocorrelations. With `--dense` it also builds each full matrix and checks every Gram entry. Lean recomputes all autocorrelations and cross products by `decide +kernel`.

## What is not covered

The result concerns modulus 23 only. It says nothing about ordinary Hadamard matrices at the seed orders, and nothing about orders that are not multiples of four. The earlier certificate for 17, 19 and 23 took its base orders from the census of ordinary Hadamard orders; that input is not used here, and we did not check it. Kline's threshold at 23 was not computed, so "finite range" means the orders below it. We did not look for extension blocks outside the skew-core and regular-square families, so the bound 4784 and the count of 83 seeds are not claimed to be optimal. [Earlier certificate](hadamard_small_prime_cover.md)

## Independent review

An internal independent review (a separate agent, 27 November 2026) could not falsify the theorem. Its record, strongest objection and disposition are in the research register. [Review record](../../HADAMARD-REVIEW.md#targets-opened-on-the-evening-of-27-november-2026)
