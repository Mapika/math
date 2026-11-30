# Increasing the order by a weighing-matrix minor

Let $M>0$. A sign matrix $H$ of order $n$ is $M$-modular Hadamard if $HH^T\equiv nI\pmod M$. A weighing matrix $W$ of order $s$ and weight $l$ has entries in $\{0,1,-1\}$ and $WW^T=lI$. Choose a sign matrix $C$ by giving the zero entries of $W$ arbitrary signs and keeping all its nonzero entries.

**Enlargement theorem.** Suppose $H$ contains $C$ as a submatrix on independently chosen rows and columns, and $n\equiv4l\pmod M$. There exists an $M$-modular Hadamard matrix of order $n+sM$ containing the same $C$. Iteration gives every order $n+tsM$ for $t\ge0$. For any $l\ge0$ the order $s$ can be taken to be $2^l$, so the step introduces no odd prime outside the modulus. [Formal enlargement and weight construction](../../Unsolved/Papers/HadamardWeighingMinor.lean)

Put $v=M+1$. Replace each selected row and column by $v$ copies, with phases $0,\dots,v-1$. Copy a cell of $H$ whenever at least one of its coordinates is unselected. In a selected cell $(i,j)$ use the $v\times v$ block
\[
 C_{ij}J_v-2W_{ij}(J_v-I_v).
\]
At $W_{ij}=0$ the block is constant. On the support of $W$, it is $C_{ij}(2I_v-J_v)$. In particular all entries are signs and the common phase-zero submatrix is $C$.

For two phase rows $a,b$ and one selected column group, write $c,e$ for the two old signs and $u,w$ for their entries of $W$. For an unselected row, take the weight entry to be zero and choose any phase. The block dot product is
\[
 \sum_y(c-2u\,\mathbf1_{y\ne a})(e-2w\,\mathbf1_{y\ne b})
 \equiv ce-4uw\,\mathbf1_{a\ne b}\pmod M .
\]
The two single indicators each have sum $v-1$. The product has sum $v-1$ for equal phases and $v-2$ for unequal phases. After summing over column groups, distinct old rows have the same zero product, because distinct weight rows are orthogonal. Two distinct copies of one row have product $n-4l$. This verifies the full row Gram. To obtain every weight, start with the symmetric matrix $W_0=[0]$ and take
\[
 W_{l+1}=\begin{pmatrix}W_l&I\\ I&-W_l\end{pmatrix}.
\]
It is symmetric and its square is $(l+1)I$. The construction uses ordinary weighing matrices and a retained sign minor. Weighing matrices and orthogonal-design substitution have a classical literature. The proof here concerns the modular correction by their Gram and the resulting additive step. [Orthogonal-design constructions](https://documents.uow.edu.au/~jennie/WEBPDF/112_1987.pdf) · [Earlier sign-minor construction](hadamard_marked_minor.md)

## An explicit expansion

Take the ordinary Paley matrix of order 12 with first row and column all $+1$. In its $11\times11$ core, the diagonal is $-1$ and position $(i,j)$ off the diagonal is the quadratic character of $j-i$ in $\mathbf F_{11}$. Take rows $(0,1,2,3)$ and columns $(0,1,2,4)$, numbering the full matrix from zero. They agree on the support of
\[
 W=\begin{pmatrix}1&1&1&0\\1&-1&0&1\\1&0&-1&-1\\0&1&-1&1\end{pmatrix},
 \qquad WW^T=3I.
\]
Thus orders $12+4tM$ all exist modulo $M$. The integer replay constructs the first two enlargements at $M=24$, order 108 and 204, and checks every row pair together with preservation of the minor after both enlargements. [Replay](hadamard_weighing_minor.py)

## Quarter-orders at the primes 3, 5 and 7

**Application.** For every fixed $M=2^e3^a5^b7^c$ with nonnegative exponents, every sufficiently large multiple of four supports an $M$-modular Hadamard matrix. In particular this covers all four-divisible orders sufficiently far out at $M=840$, including quarter-order $93\pmod {210}$.

We may increase the binary exponent so that $8\mid M$ and then reduce modulo the original modulus. Take any odd quarter-order residue $k\bmod M$, with positive representative $l=k$. The step above is $D=2^lM$. Consider each odd $z\bmod D$ above $k$. We need one marked starting order $4j$ with $j\equiv z\pmod D$. Its step then reaches every sufficiently large order $4i$ with $i\equiv z\pmod D$.

The six integers $u=1,11,13,17,19,23$ are T-sequence lengths coprime to 105. For each $z\bmod 105$ at least one satisfies $\gcd(2z-u,105)=1$, a check of 105 residues. At $z=93$ one may take $u=13$. Choose a prime $Q$ in the class $2zu^{-1}-1\bmod 4D$. This class is prime to $4D$ and is $1\bmod4$. Dirichlet gives arbitrarily large choices. Turyn’s symmetric circulant Williamson quadruples of order $(Q+1)/2$, substituted by Cooper–Wallis into the design from T-sequences of length $u$, give an ordinary matrix of order $4j$ with $j=u(Q+1)/2\equiv z\pmod D$. Once sufficiently large this matrix contains the specified $C$ by Frankl–Rödl–Wilson, Theorem 1.4. There are finitely many residues for fixed $M$, so the largest of these thresholds suffices for every odd quarter-order. Doubling covers orders $8\bmod16$. Earlier work covers all sufficiently large multiples of sixteen at any fixed modulus. [T-sequences](https://arxiv.org/abs/1007.5434) · [Turyn](https://doi.org/10.1016/0097-3165(72)90095-7) · [Cooper–Wallis](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/construction-for-hadamard-arrays/8842ACA441F6CBF1272F7D4B58E84D11) · [Frankl–Rödl–Wilson](https://www.renyi.hu/~pfrankl/j55.pdf) · [Sixteen-divisible orders](hadamard_marked_minor.md#orders-divisible-by-sixteen-at-every-positive-modulus)

The same finite test works for any fixed odd support whose residues pass it. A separate square-order T-matrix construction subsequently supplies ordinary starting matrices for **every** positive modulus and every quarter-order progression. The Lean module here proves the enlargement and the existence of a template for every weight. The six-length calculation provides a direct proof at 840 with smaller classical inputs. [Unrestricted theorem](hadamard_all_moduli.md)
