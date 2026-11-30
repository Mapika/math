# Every sufficiently large multiple of four at every fixed modulus

The finite-field input in this derivation has since been proved in Lean. The combined theorem establishes existence at all sufficiently large multiples of four for every fixed modulus. [Combined theorem](../Unsolved/Papers/HadamardAllModuliUnconditional.lean) · [Proof of the finite-field input](../search/Wiki2/xia_difference_sets_blueprint.md)

**Theorem.** For every positive integer $M$ there is $B(M)$ such that every $n\ge B(M)$ divisible by four admits a sign matrix $H$ with $HH^T\equiv nI\pmod M$. For $4\mid M$, this describes the whole order spectrum above the threshold. The result is asymptotic in $n$, with the modulus fixed throughout.

Kline’s Theorem G proves large-order existence with a modulus-dependent power of two dividing the order. Theorems C, E and F already give divisibility by four for odd primes, powers of two and certain composites; Theorem H covers additional residue classes. Here the divisor four works for every fixed modulus, using the published Xia–Xia–Seberry–Zuo theorem described below. The separate divisor-eight theorem is fully formalized for every fixed modulus. [Kline’s archived paper](https://doi.org/10.5281/zenodo.24421216) · [Lean proof for multiples of eight](../Unsolved/Papers/HadamardEightAsymptotic.lean)

The ordinary-matrix input has a separate conclusion. For every $D>0$ and every integer $z$, there are arbitrarily large ordinary Hadamard matrices of order $4j$ with $j\equiv z\pmod D$. The construction takes primes in a fixed reduced residue class and applies a fixed affine transformation to their orders. Egan et al.'s Problem 12 asks for ordinary matrices at **every** member of one infinite arithmetic progression. That question remains open. [Egan et al., §5.5, Problem 12](https://arxiv.org/html/2610.27175v2#S5.SS5)

## Square-order multipliers

Let $q$ be a prime congruent to three modulo eight and $G=(\mathbf F_{q^2},+)$. There are four integer functions $T_1,\dots,T_4$ on $G$ with exactly one nonzero value, a sign, at each point, satisfying

$$
   \sum_i T_i T_i^*=q^2[0]\qquad\text{in }\mathbf Z[G].
$$

Here multiplication is convolution and the involution sends $[x]$ to $[-x]$.

This is the square-order T-matrix theorem of Xia, Xia, Seberry and Zuo. The required development over this particular abelian group follows directly from their Theorem 6 and the even point multiplicities in the paragraph before Theorem 7. Their four subsets $D_i\subset G$ each have size $q(q-1)/2$. Each nonzero difference occurs $q(q-2)$ times in total. Put $a_i=1-2\mathbf1_{D_i}$. Their total periodic autocorrelation at a nonzero shift is $4q^2-8q(q-1)+4q(q-2)=0$. At zero it is $4q^2$. At each point, even membership makes the four signs a row or a negated row of the symmetric Sylvester matrix $H_4$. Thus $T=H_4 a/4$ has exactly one entry $\pm1$ there, and $H_4H_4^T=4I$ divides the summed autocorrelation by four. This derivation uses the additive group of the field, which generally is noncyclic. [Xia et al., *A new method for constructing T-matrices*, §§4–5, Theorems 6–7](https://documents.uow.edu.au/~jennie/WEBPDF/2005_11.pdf)

For the smallest prime $q=3$, the source parameter $m=(q-3)/8$ is zero, which is permitted. Choosing a field basis identifies the additive group with $(\mathbb Z/q\mathbb Z)^2$. Its ordered difference count is exactly the shift count in the Lean hypothesis. [Xia et al., printed p. 77](https://ajc.maths.uq.edu.au/pdf/32/ajc_v32_p061.pdf#page=17)

The same prime-power family of T-matrices already appears in the earlier work of Xia and Xia. We use the later difference-set formulation because it also gives the additive coordinates and pointwise parity in the formal hypothesis. [Xia and Xia, 1999](https://doi.org/10.1002/%28SICI%291520-6610%281999%297%3A4%3C269%3A%3AAID-JCD4%3E3.0.CO%3B2-L)

## Two Paley denominators

We use two families of ordinary matrices of order $4b$ consisting of $4\times4$ circulant blocks of size $b$. For $e=2$, take any prime $P\equiv1\pmod4$ and set $b=(P+1)/2$. For $e=4$, take any prime $P\equiv3\pmod8$ and set $b=(P+1)/4$. In each case $b$ is odd. The first family can also be obtained from Turyn's circulant Williamson quadruples. For the second, the four-block presentation of the Paley matrix and its use with the Seberry–Yamada product are explicitly recorded in the recent construction literature. [Turyn](https://doi.org/10.1016/0097-3165(72)90095-7) · [Paley blocks and T-matrix products](https://generalised.si/research/hadamard-matrices) · [2026 survey, §4](https://arxiv.org/html/2610.27175v2#S4)

Here is one construction for both denominators. Regard $\mathbf F_{P^2}$ as a two-dimensional vector space over $\mathbf F_P$. Its norm-one torus has a subgroup of order $b$, acting by determinant-one multiplication. Its action on the $P+1$ projective lines is free. An element that preserves a line must be a scalar in $\mathbf F_P$, and the only norm-one scalars are $\pm1$, of which only $1$ lies in the subgroup of odd order. In every orbit choose a nonzero vector on one line and transport it equivariantly. Write $v_i$ for the resulting vectors and $C_{ij}=\chi(\det(v_i,v_j))$, with $\chi$ the quadratic character extended by zero. The simultaneous cyclic action preserves every entry of $C$.

The diagonal of $CC^T$ equals $P$. For distinct $i,j$, write a third line in the basis $(v_i,v_j)$ as $[v_i+t v_j]$ or $[v_j]$. Changing its representative by a scalar leaves the product of its two character values unchanged. Up to a fixed sign the summand at a finite parameter is $\chi(t)$, and the last line contributes zero. Hence $CC^T=PI$ and $C^T=\chi(-1)C$. When $e=4$, $C+I$ is a Hadamard matrix on four orbits. When $e=2$, use the ordinary Paley-II matrix

$$
   \begin{pmatrix} C+I&C-I\\ C-I&-C-I\end{pmatrix}.
$$

It has four orbits across its two copies of the projective line. Indexing each orbit by the same generator gives all sixteen blocks as elements $N_{ij}$ of the cyclic group ring $\mathbf Z[\mathbf Z/b]$, with sign coefficients.

The Seberry–Yamada substitution works directly on $G\times\mathbf Z/b$. Set

$$
     A_j=\sum_{i=1}^4 T_i\otimes N_{ij}.
$$

Their coefficients are signs since the $T_i$ have disjoint exhaustive supports. The block row identity for the Paley matrix is $\sum_j N_{ij}N_{kj}^*=4b\,\delta_{ik}[0]$. Summing $A_j A_j^*$ over $j$ consequently gives $4bq^2[0]$. The abelian-group Goethals–Seidel array of these four signs has order $4bq^2$ and ordinary orthogonal rows. Both the inversion permutation in the array and the commuting group-ring products are available on this product group, irrespective of cyclicity. [Seberry–Yamada, *Products of Hadamard, Williamson and other orthogonal matrices using M-structures*](https://documents.uow.edu.au/~jennie/WEBPDF/139_1990.pdf) · [Abelian-group Goethals–Seidel array](../Unsolved/Papers/HadamardGoethalsSeidel.lean)

## Choosing an ordinary starting order

Fix $D>0$ and choose an odd integer $z$. We first choose $e\in\{2,4\}$ and $q\equiv3\pmod8$ so that both $q$ and $ez-q^2$ are units modulo every odd prime dividing $D$.

At the prime three choose $e=4$ if $2z\equiv1\pmod3$ and $e=2$ otherwise. Then $ez\not\equiv1\pmod3$. At every $r\ge5$ dividing $D$ there are at least two distinct nonzero squares, so choose $a_r\ne0$ with $a_r^2\ne ez\pmod r$. At three take $a_3=1$ if needed. Dirichlet’s theorem and the Chinese remainder theorem supply a prime $q$ congruent to three modulo eight and to each $a_r$ modulo $r$.

Now $q^2$ is a unit modulo $8D$. In a second application of Dirichlet, take arbitrarily large primes in the class

$$
             P\equiv ez(q^2)^{-1}-1\pmod {8D}.
$$

It is odd, and its reduction at each odd $r\mid D$ is nonzero by the choice of $a_r$. For $e=2$ it is $1\pmod4$, and for $e=4$ it is $3\pmod8$. Thus the two preceding constructions apply with their specified hypotheses. Since $e\mid8$, cancellation gives

$$
             j=q^2(P+1)/e\equiv z\pmod D.
$$

These ordinary quarter-orders grow without bound for a fixed $q$. For general $z$, choose a positive representative $2^t z_0$ with $z_0$ odd; tensor each matrix supplied at $z_0\pmod D$ with the Sylvester matrix of order $2^t$. This proves the ordinary progression assertion, including the zero class.

## Filling the progressions at fixed modulus

Choose a nonnegative representative $l$ of each quarter-order class modulo $M$. Set $s=2^l$, $D=sM$, and fix a sign completion $C$ of the weighing matrix of weight $l$ and order $s$ constructed by the symmetric doubling recursion. Fix each class $z\bmod D$ above $l\bmod M$. There is an ordinary matrix of order $4j$ in that class large enough to contain $C$ on selected rows and columns, by the ordinary progression result and Frankl–Rödl–Wilson’s Theorem 1.4. Reduction modulo $M$ gives a marked matrix and $4j\equiv4l\pmod M$.

The weighing-minor enlargement preserves that same $C$ and adds $D$ to the matrix order at each application. If $i\ge j$ and $i\equiv z\pmod D$, then $4i-4j$ is a nonnegative multiple of $D$. It follows that $4i$ occurs. The largest of the finitely many thresholds for $l,z$ gives $B(M)$. If $4\mid M$ and $n\ge3$, switch column signs to make the first row all ones. For two further rows with sums $S_1,S_2$ and dot product $d$, the number of positions at which both signs are positive satisfies $4N_{++}=n+S_1+S_2+d$. Orthogonality makes all three latter terms multiples of four, hence $4\mid n$. [Frankl–Rödl–Wilson, Theorem 1.4](https://www.renyi.hu/~pfrankl/j55.pdf) · [Enlargement certificate](../Unsolved/Papers/HadamardWeighingMinor.lean)

## Scope and verification

The modular construction literature includes Kuperberg’s prime-modulus spectrum, Eliahou–Kervaire's modular counterpart to the ordinary Hadamard conjecture, Eliahou's power-of-two constructions, and the 2026 survey. Those sources and the ordinary construction papers supply the classical results cited above. The conclusion here concerns each fixed positive modulus and a threshold that may depend on it. Orders below the threshold require a separate argument for the modulus in question. [Eliahou–Kervaire](https://morfismos.cinvestav.mx/sites/default/files/Upload/vol07-n2-2.pdf) · [Kuperberg](https://arxiv.org/abs/1409.0148) · [Eliahou](https://doi.org/10.1007/s10801-026-01544-5) · [2026 survey](https://arxiv.org/html/2610.27175v2#S5.SS4)

The independent integer replay constructs Xia et al.'s supplementary difference sets for $q=3,11$ using their equation (36), checks every nonzero difference, and computes the four T-functions. It constructs the Paley blocks from the norm-one torus, verifies their cyclic presentation, builds the entire Goethals–Seidel matrix and checks every row pair at orders 108, 252 and 1452. Five explicit prime selections are checked modulo 120120, including both choices of $e$. [Full integer replay](../examples/hadamard_matrices.py)

The Lean theorems `ordinary_progression_of_xia`, `integer_matrices_of_xia`, and `eventual_iff_of_xia` have one external mathematical input, `XiaDifferenceSets`. This is the published existence of the four supplementary difference sets with the stated counts and point parity for every prime $q\equiv3\pmod8$. Given these sets, Lean verifies the Walsh transform, both four-block Paley constructions, their abelian product, the ordinary progression and the enlargement to all large multiples of four. For multiples of eight, the separate theorem `HadamardEightAsymptotic.integer_matrices` runs unconditionally in Lean. [Three formal statements and the exact hypothesis](../Unsolved/Papers/HadamardAllModuliInputs.lean) · [Walsh transform](../Unsolved/Papers/HadamardXiaTMatrix.lean) · [Paley orbits](../Unsolved/Papers/HadamardPaleyFourBlocks.lean) · [Conference conversion](../Unsolved/Papers/HadamardPaleyDevelopedConference.lean) · [Abelian product](../Unsolved/Papers/HadamardAbelianProduct.lean) · [Progression and enlargement](../Unsolved/Papers/HadamardAllModuli.lean) · [Multiples of eight](../Unsolved/Papers/HadamardEightAsymptotic.lean)
