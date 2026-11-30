# Nonexistence at order 34 modulo nine and eighteen

There is no sign matrix $H$ of order 34 with $HH^T\equiv34I\pmod9$. For an even order, every off-diagonal row product is even, so the modulus-nine and modulus-eighteen conditions are equivalent. Marrero and Butson already studied order 34 for a different modulus, eleven, in Section 4 of their second paper. The familiar obstruction that $2n-2$ is a sum of two squares concerns Gram matrices attaining the real Ehlich–Wojtas bound. The two-square test below applies to a different Gram matrix forced by modular orthogonality. [Marrero–Butson](https://doi.org/10.4153/CJM-1972-114-7) · [Original Ehlich bound](https://doi.org/10.1007/BF01111249)

## The two parity groups

Suppose that $H$ exists. The off-diagonal entries of its integer Gram matrix $G=HH^T$ belong to $\{-18,0,18\}$ by the size bound. Partition the rows by the parity of their numbers of minus signs. If the Hamming distance of two sign rows is $d$, their dot product is $34-2d$. Since $d$ has the parity of the sum of the two weights, an off-diagonal Gram entry has absolute value 18 within a group and is zero between the groups.

In each nonempty group fix a row and negate other rows as necessary to make their mutual products *with the fixed row* equal to 18. A sign reversal preserves weight parity at even length. If two such rows had mutual product $-18$, then the vector obtained by subtracting both from the fixed row would have squared norm $3\cdot34-6\cdot18=-6$. Thus all entries off the diagonal within the group equal 18 after switching. Singleton groups need no switching, and an empty group contributes an empty matrix.

With $k$ rows in one parity group we obtain diagonal Gram blocks $16I_k+18J_k$ and $16I_{34-k}+18J_{34-k}$, where $J$ is all ones. A block of positive size $s$ acts by $16+18s$ on the constant vector and by $16$ on its orthogonal complement. In all cases, including $k=0,34$,
$$
  (\det H)^2=16^{32}(16+18k)(16+18(34-k)).
$$
If one block is empty, its factor $16+18\cdot0=16$ gives the requisite exponent 33 for the other block. Division by $16^{32}$ shows that the last two factors have square product in $\mathbb Q$. An integer that is a rational square is an integer square. Of the 35 values of $k$, only 17 works. The check takes the integer square root and squares it again for each candidate. [Lean arithmetic certificate](../../Unsolved/Papers/HadamardMod18Order34.lean)

## The two-square contradiction

The columns satisfy the same modular orthogonality. Over $\mathbb Z/9$, $34$ is a unit and $H(34^{-1}H^T)=I$. Taking determinants shows that $H$ is invertible, so $H^TH=34I$ there. Apply the parity and switching argument to the columns. Column permutations and sign reversals preserve $HH^T$, so both real Gram matrices can simultaneously be put in the two-block form with blocks of size 17. The row operations applied first also preserve $H^TH$.

Let $u$ be the indicator of the first row group. Then $HH^T u=322u$ and $z=H^Tu$ has integer coordinates. Since $H^TH z=322z$, the vector $z$ is constant on each column group: on the orthogonal complement of the two group indicators the eigenvalue is 16. Write the two constants as $x,y\in\mathbb Z$. Equating squared norms gives
$$
  17(x^2+y^2)=\|z\|^2=u^THH^T u=17\cdot322.
$$
But $322=7\cdot46$. The squares modulo seven are $0,1,2,4$, so $7\mid x^2+y^2$ implies $7\mid x,y$ and then $49\mid322$, a contradiction.

## A determinant-free proof in Lean

Lean starts with the sign entries and the row congruences modulo nine. The scaled transpose is a right inverse modulo nine because $4\cdot34\equiv1$. A right inverse of a square matrix over a commutative ring is its left inverse, giving the column congruences. The row switching uses the pointwise inequality $ab+ac-bc\le1$ for signs. After switching against a group representative, the first two dot products in its sum are at least 18, so the third is positive. Switching the columns preserves the resulting row Gram matrix. [Transpose proof](../../Unsolved/Papers/HadamardMod18Transpose34.lean) · [Both Gram forms from signs](../../Unsolved/Papers/HadamardMod18Obstruction34.lean)

For a nonempty row group of size $k$, write $u$ for its indicator and $z=H^T u$. Its squared norm is $k(16+18k)>0$. The column Gram equation gives $kz_j=\sum_{t\text{ in the group of }j}z_t$. Hence $z$ is constant on each column group, and a nonzero constant can occur only on a group of size $k$. If the constants on both groups are nonzero, then $2k=34$, and the norm identity represents 322 as a sum of two squares. Otherwise, $16+18k$ is the square of the single nonzero constant. For $1\le k\le34$, this permits only 10 and 26. Including empty groups, no two sizes in $\{0,10,26\}$ sum to 34. This proves nonexistence independently of the determinant-square enumeration. [Two-group argument](../../Unsolved/Papers/HadamardMod18Block34.lean) · [Final equivalence](../../Unsolved/Papers/HadamardMod18Exact.lean)

## The next order, 70

A symmetric $2$-$(69,17,4)$ design exists. Given its incidence matrix $D$ with blocks as rows, border $J-2D$ by a row and a column of $+1$ entries, including the corner. Two distinct core rows have signed dot product $1+69-4(17-4)=18$. The border and a core row have dot product $1+69-2\cdot17=36$. This gives an 18-modular Hadamard matrix of order 70. The design is due to Shrikhande and Singhi; Topalova later classified all four such designs with an automorphism of order thirteen. [Topalova](https://doi.org/10.1016/S0378-3758(00)00307-4) · [Construction and orbit description](https://www.atlantis-press.com/article/125999304.pdf)

For the finite certificate, index the points by $A,B,C,D$ and $(i,j)$ with $1\le i\le5$ and $j\in\mathbb Z/13$. Translate all $j$ together and cyclically permute $A,B,C,D$ and the first four groups together. Start with three blocks:

| Fixed points | First group | Second group | Third group | Fourth group | Fifth group |
|---|---|---|---|---|---|
| $A,B,C,D$ | all | | | | |
| $A$ | $1,3,9$ | $2,5,6$ | $4,10,12$ | $7,8,11$ | $0,4,10,12$ |
| | $0,1,3,9$ | $0,1,3,9$ | $0,1,3,9$ | $0,1,3,9$ | $0$ |

These give orbits of sizes 4, 52 and 13. The table specifies the subscripts actually verified. We recovered the four fifth-group subscripts in the second block by checking intersections and used the same four-point set in the first four groups of the third block. The kernel computes the signed products of all distinct rows, so existence at 70 is independent of any transcription of the published table. Run `lake build Unsolved.Papers.HadamardMod18Design70` for the full sign-matrix theorem. [Lean witness](../../Unsolved/Papers/HadamardMod18Design70.lean)

The remaining progression is now covered. A bordered triangular graph gives order 106, a period-71 complementary pair gives order 142, and a 109-point block raises each of 70, 106 and 142 by 108 indefinitely. Thus 34 is the largest isolated even exception at moduli nine and eighteen. [Complete even spectrum](hadamard_mod_18_exact.md)
