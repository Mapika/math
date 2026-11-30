# A modular Hadamard matrix of every order divisible by four at modulus 36

**Public prior work.** Kline’s Theorem F (21 November 2026) gives every sufficiently large multiple of four at each modulus $4p^a$ with $p$ an odd prime, which includes 36. The proof here also covers the orders below his threshold. [Kline, Theorems A–H](https://doi.org/10.5281/zenodo.24421216)

For each positive integer $k$ there is a $4k\times4k$ integer sign matrix $H$ such that $HH^{\mathsf T}\equiv 4k I\pmod {36}$. The same witness gives the congruences modulo 9 and 18. The Lean proof constructs the matrices from finite fields, explicit periodic words and smaller matrices. [Full theorem and integer formulation](../../Unsolved/Papers/HadamardModThirtySix.lean)

Eliahou and Kervaire studied this all-orders question for composite moduli and gave a complete result at 32. Kuperberg's extension method gives a way to increase the order using a symmetric design. Our proof specializes these methods to modulus 36. Five residue classes follow from prime-character blocks. The remaining difficult class uses the projective plane of order eight at modulus 18 and two explicit seeds. These authors and the 2026 survey are the sources for the prior-art check. [Eliahou–Kervaire](https://doi.org/10.1016/j.disc.2005.02.021) · [Kuperberg](https://doi.org/10.1002/jcd.21522) · [Egan et al., §5.4](https://arxiv.org/html/2610.27175v2#S5.SS4)

## Five prime-product recurrences

Write $N=4k$. For primes $p,q\equiv3\pmod4$, with $pq\equiv1\pmod{36}$ and $N\equiv q+1\pmod{36}$, the character-block extension takes a positive order $N$ to $N+pq-1$. The table lists the increments in $k$. Each increment is a multiple of nine, so repeated extension covers the class once the initial positive values of $k$ up to the increment have been covered. [Character-block extension](../../Unsolved/Papers/HadamardModularExtension.lean)

| $k\bmod9$ | $p$ | $q$ | $(pq-1)/4$ |
|---:|---:|---:|---:|
| 2 | 31 | 7 | 54 |
| 3 | 23 | 11 | 63 |
| 5 | 19 | 19 | 90 |
| 6 | 11 | 23 | 63 |
| 8 | 7 | 31 | 54 |

The largest initial order is 344. Ordinary skew Hadamard matrices cover the initial orders through 128. Above 128, the proof uses Paley matrices, one tensor product, and three Goethals–Seidel arrays. At 156 and 188 the four words of length $k$ consist of three and two negative singletons respectively, with the other words constant $+1$. Their combined nonzero-shift correlations are 144 and 180. At 236 two negative singletons and two identical Paley words of length 59 give $2(59-4)-2=108$. All three correlations are divisible by 36. Lean verifies the masks and exhausts the initial orders in the five classes. [Small skew matrices](../../Unsolved/Papers/HadamardSmallSkew.lean) · [Goethals–Seidel checker](../../Unsolved/Papers/HadamardMaskCheck.lean)

For $k\equiv0,1\pmod9$, use $J$ and $J-2I$ at order $4k$, respectively. For $k\equiv4\pmod9$, the matrix $J-2I$ is 9-modular at order $k$. Tensoring it with an ordinary order-four Hadamard matrix multiplies both order and modulus by four. [Tensor scaling](../../Unsolved/Papers/HadamardTensorScale.lean)

## The class $k\equiv7\pmod9$

We first construct an 18-modular matrix of order $2k$. The signed incidence matrix $S=J-2D$ of the projective plane $\mathrm{PG}(2,8)$ has order 73, with nine points on each line and one point common to distinct lines. Thus its row sum is $73-18=55\equiv1\pmod{18}$, and its distinct-row dot product is $73-4(9-1)=41\equiv5\pmod{18}$. At an order $t=2k\equiv14\pmod{18}$, these are exactly the conditions for the signed extension. Normalize the existing matrix, delete its first row and column, insert $S$ as the other diagonal block and fill the two cross blocks with $+1$. Both the row sums and the distinct-row products of the old core are congruent to $-1$ modulo 18. The distinct-row products in the joined matrix therefore vanish modulo 18. This gives $t\mapsto t+72$, or $k\mapsto k+36$. [Projective incidence counts](../../Unsolved/Papers/HadamardProjectiveDesign.lean) · [Signed extension](../../Unsolved/Papers/HadamardModularExtension.lean)

Four starting values $k=16,25,34,43$ suffice. Ordinary matrices give the half-orders 32 and 68. For the other two, use two sign functions on an abelian group of order $k$ whose periodic autocorrelations sum to a multiple of 18 at each nonzero shift. The two-circulant array then has order $2k$. At $k=25$ index the plane by $x+5y$, with $x,y\in\{0,1,2,3,4\}$. The negative supports are $\{0,1,2,5,7,11,18\}$ and $\{0,12,22\}$. Each nonzero difference occurs twice across the two sets. At $k=43$ the negative positions are given by the set bits of the hexadecimal cyclic masks `0x53562b01be6` and `0x7edf3ffffbc`, numbered from zero. The kernel checks all shifts in both groups. A separate Python replay builds the entire integer matrices and checks every row-product congruence. [Pair certificates](../../Unsolved/Papers/HadamardMod36PairSeeds.lean) · [Independent integer replay](hadamard_mod_36.py)

These seeds and the recurrence give every $k\equiv7\pmod9$ from 16 onward. The remaining $k=7$ has an ordinary order-28 Hadamard matrix. For all the others, tensor the 18-modular matrix at $2k$ with the ordinary order-two matrix to obtain the required 36-modular matrix at $4k$.

Run `lake build Unsolved.Papers.HadamardModThirtySix` to check the theorem and `python3 search/Wiki2/hadamard_mod_36.py` for the independent seed and projective-block replay.

## The order spectra at moduli 9 and 18

For every $n\ge1232$ the following table gives necessary and sufficient conditions. The original uniform theorem used 15,984. [Sharper odd cutoff](hadamard_mod_9_odd.md#the-six-odd-progressions) · [Exact even orders](hadamard_mod_18_exact.md) A sign matrix here has all off-diagonal row products divisible by the indicated modulus.

| Modulus | Even orders | Odd orders |
|---|---|---|
| 9 | All except $n\equiv6,30\pmod{36}$ | Exactly $n\equiv0,1,4,7\pmod9$ |
| 18 | All except $n\equiv6,30\pmod{36}$ | None |

The two excluded even classes fail at every order. The earlier bound paid for up to twelve applications of a length-1332 construction. The subsequent 109-point extension gives the exact even spectrum at all sizes. [Exact even-order classification](hadamard_mod_18_exact.md) The even-order spectra at 9 and 18 coincide at every size because a sum of an even number of signs is even. A separate Gram-matrix argument excludes order 34, while the known 69-point design supplies a kernel-checked order-70 matrix. [Small-order proof and certificate](hadamard_mod_18_order34.md)

An odd-sized row dot product cannot vanish modulo 18 when there are at least two rows. [Full Lean classification](../../Unsolved/Papers/HadamardModEighteen.lean) · [Cyclic design and integer replay](hadamard_mod_9_odd.md)

### Why the two even classes fail

Suppose $p$ is prime, $p\mid n$, $p^2\nmid n$ and $HH^t\equiv nI\pmod{p^2}$. Set $c=n/p$ and write $HH^t=p(cI+pE)$. Over $\mathbb F_p$, the reduction $D$ of $H$ satisfies $DD^t=0$. The row space is therefore self-orthogonal, so its dimension $r$ is at most $n/2$.

For the opposite inequality, take $y\in\ker D^t$ and an integer lift $Y$. Write $H^tY=pZ$. Dividing $HH^tY=p(cI+pE)Y$ by $p$ and reducing modulo $p$ gives $D\bar Z=cy$. Because $c$ is a unit, $\ker D^t\subseteq\operatorname{im}D$. Hence $n-r\le r$, giving $2r=n$.

Choose $r$ independent rows and permute the columns until their generator matrix is $[P\ Q]$ with $P$ nonsingular. Both blocks are square. Self-orthogonality gives $PP^t=-QQ^t$, so $Q$ is nonsingular and $(-1)^r=(\det P/\det Q)^2$. If $p\equiv3\pmod4$, then $-1$ is a nonsquare and $r$ must be even. In particular $4\mid n$. The argument uses only a Gram congruence at $p^2$ and works for every multiple of that modulus. Taking $p=3$ rules out the two even classes in the table. The half-rank and discriminant arguments both have Lean proofs. [Prime-square proof](../../Unsolved/Papers/HadamardPrimeSquareObstruction.lean) · [Classical comparison for weighing matrices](https://www.math.is.tohoku.ac.jp/~mharada/Paper/weighing.pdf)

### Constructions for the even orders

At orders $2\bmod18$, the order-two matrix is the starting point. Adding the Paley core of size 19 increases the order by 18. Its negative entries in each row are translates of the nine nonzero squares modulo 19. Its row sum is one and its unequal rows have inner product $-1$. Orders $0,4\bmod18$ use $J$ and $J-2I$. At $8\bmod18$ double the elementary $9$-modular half-order matrix. At $14\bmod18$ use the order-eight projective plane construction described above for orders at least 32.

At orders $10\bmod36$, three pairs of cyclic words with periods 23, 41 and 59 yield orders 46, 82 and 118. Their combined autocorrelations at every nonzero shift are 18, 18 and 54 respectively. Above these seeds subtract 126 to reach a multiple of four, then apply the length-63 regular-square extension twice modulo nine. The earlier large-order proof in class $34\bmod36$ used the same length-1332 construction as the odd class seven modulo nine. The 109-point block now covers this even class from 70 onward. The number of negative entries and every nonzero-shift correlation of this cyclic word can be reproduced directly. [Verified seeds and progression](../../Unsolved/Papers/HadamardModEighteen.lean) · [Length-1332 construction](hadamard_mod_9_odd.md)

Marrero–Butson give the elementary classes and the modulus-three spectrum. Kuperberg studies prime moduli and small odd orders. The recent update by Eliahou constructs order classes at modulus 64. We found no earlier statement of the combined large-order classification above. Independent review of priority is pending. [Marrero–Butson](https://doi.org/10.4153/CJM-1972-114-7) · [Kuperberg](https://arxiv.org/abs/1409.0148) · [Eliahou](https://doi.org/10.1007/s10801-026-01544-5)

Run `lake build Unsolved.Papers.HadamardModEighteen` and `python3 search/Wiki2/hadamard_mod_9_odd.py` to check the classification and replay the cyclic design.
