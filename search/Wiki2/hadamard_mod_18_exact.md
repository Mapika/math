# All orders of modular Hadamard matrices at modulus eighteen

An 18-modular Hadamard matrix exists at order one and at precisely the even positive orders outside the two classes $6,30\pmod{36}$ and the three additional exceptions $10,14,34$. The same even orders work modulo nine. The last exception to the eventual residue rule is 34, so 35 is the least integer threshold for that rule.

The earlier construction covers all admissible even orders larger than 14 outside $34\pmod{36}$. The prime-square rank obstruction excludes both forbidden classes at every size. Below 18, orthogonality modulo 18 is ordinary integer orthogonality, and order 34 is excluded by the two parity-group Gram matrices. An odd-sized sum of signs cannot vanish modulo 18. This leaves the progression beginning at 70. [Earlier constructions](hadamard_mod_36.md) · [Order 34 and the seed at 70](hadamard_mod_18_order34.md)

## The other two seeds

For $d\equiv6,15\pmod{36}$, index the matrix by the empty set and the two-subsets of a $d$-set, and put $H_{A,B}=(-1)^{|A\cap B|}$. If $A\ne A'$, their symmetric difference has size $t=2$ or $4$. Exactly $t(d-t)$ two-subsets meet this difference in one vertex. The row dot product is therefore
$$
  1+\binom d2-2t(d-t).
$$
Both expressions vanish modulo 18 in the stated classes. Taking $d=15$ gives order 106 and dot products 54 and 18. Its core signs record adjacency in the classical triangular graph on the edges of $K_{15}$. [Lean proof of the complete family](../../Unsolved/Papers/HadamardMod18Johnson.lean) · [Triangular designs](https://combinatorialpress.com/um-articles/vol-126/an-updated-table-of-two-associate-class-triangular-designs/)

At order 142 use the two circulants on $\mathbb Z/71$ whose negative supports have masks `0x28640130ac28021e2` and `0x4404064921611ec55c`, with position zero in the least significant bit. Their support sizes are 20 and 25. Across both supports each nonzero difference occurs 14 times, giving combined periodic autocorrelation $142-4(20+25-14)=18$. The ordinary two-circulant array $\left(\begin{smallmatrix}A&B\\-B^T&A^T\end{smallmatrix}\right)$ has zero cross products between its halves. Both supports are unions of orbits of multiplication by five. [Classical modular sequence constructions](https://doi.org/10.1002/jcd.1007) · [Lean certificate](../../Unsolved/Papers/HadamardMod18Period71.lean)

## The 109-point extension block

Partition the 109 indices into three groups of size 15 followed by four of size 16. In a 15-point diagonal block take the circulant $P$ with $P_{a,b}=-1$ precisely when $a-b$ modulo 15 lies in $\{1,3,6,7,9,10,11\}$. This is a $(15,7,3)$ difference set. In a 16-point diagonal block take $(J_4-2I_4)\otimes(J_4-2I_4)$, which has row sum four and orthogonal rows. Fill all off-diagonal blocks with ones. Multiply each block by its sign in the following array:
$$
\begin{pmatrix}
+&-&+&-&-&+&+\\
-&+&+&+&+&-&-\\
+&+&-&-&-&-&-\\
+&-&-&-&-&+&-\\
+&-&-&-&-&-&+\\
-&+&-&-&+&-&-\\
-&+&-&+&-&-&-
\end{pmatrix}.
$$
Call the result $S$. Its row sums are $-35$ and $1$, with multiplicities 79 and 30. Its unequal integer row products are $-51,-15,21,93$, with multiplicities 1185, 1474, 2432 and 795 over unordered pairs. Thus all row sums are one and all unequal products are three modulo 18. These equalities also hold modulo nine.

Normalize a seed of order $n\equiv16\pmod{18}$ to have a positive first row and column and delete both, leaving a core $C$. Set
$$
 H'=\begin{pmatrix} C&J\\J&S\end{pmatrix}.
$$
Every core row sum and every unequal core row product is $-1\pmod{18}$. The three kinds of unequal products in $H'$ are $-1+109$, $-1+1$, and $(n-1)+3$, all zero modulo 18. This adds 108 to the order. The same proof works modulo nine at every order $n\equiv7\pmod9$. The bordering operation is Kuperberg's modular design construction. The seven-block choice supplies its required 109-point input. [Kuperberg](https://arxiv.org/abs/1409.0148) · [Lean verification of the block and extension](../../Unsolved/Papers/HadamardMod18Step.lean)

The seeds 70, 106 and 142 represent all three classes modulo 108 lying in $34\pmod{36}$. Iteration covers every order in that progression from 70 on. In particular the 69-point core and $S$ give order 178 directly.

## Verification and priority

Run `lake build Unsolved.Papers.HadamardMod18Exact` and `python3 search/Wiki2/hadamard_mod_18_exact.py`. The Python replay reconstructs the complete matrices of orders 70, 106, 142 and 178 and counts every unequal integer row product. Lean verifies the complete integer equivalence at every order, including the matrix obstruction at 34, and the exact equivalence at every even order for modulus nine. [Classification in Lean](../../Unsolved/Papers/HadamardMod18Exact.lean) · [Independent integer replay](hadamard_mod_18_exact.py) · [Order-34 proof](hadamard_mod_18_order34.md)

Marrero and Butson's elementary constructions, the modular complementary-sequence literature, and Kuperberg's design extension are prior work. The November 2026 search also checked modulus-nine formulations and the period-71 difference-family parameters. We located no published exact order spectrum at eighteen. Priority of the 109-point block and the spectrum has not been externally reviewed. [Marrero–Butson](https://doi.org/10.4153/CJM-1972-114-7) · [Eliahou–Kervaire](https://doi.org/10.1016/j.disc.2005.02.021) · [2026 survey](https://arxiv.org/html/2610.27175v2#S5.SS4)
