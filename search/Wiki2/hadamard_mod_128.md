# Modular Hadamard matrices modulo 128 at every multiple of four

On 27 November, Mapika/math publicly released the modulus-128 Lean proof at 12:34:57 UTC. At 14:01:24 UTC the same day, Yat Chun Daniel Li deposited a public record claiming the all-orders results at moduli 128 and 256. The record describes restricted proof and verification files. The public history was rewritten and the releases republished at 17:55 UTC the same day, so the first timestamp can no longer be checked on GitHub. The underlying order of discovery is unknown. [Rewrite record](../../HADAMARD-REVIEW.md#public-history-rewrite-27-november-2026) · [Li’s record](https://doi.org/10.5281/zenodo.24590879)

**Public prior work.** Kline’s Theorem E gives modulus 128 at all sufficiently large multiples of four. The present finite seed proof includes every positive multiple of four. [Kline, Theorems A–H](https://doi.org/10.5281/zenodo.24421216)

Every positive multiple of four admits an integer sign matrix $H$ of order $n$ satisfying $HH^{\mathsf T}\equiv nI\pmod{128}$. The unconditional Lean proof constructs the finite seeds, applies the unequal-core induction and proves the integer Gram congruence at every order. The original numerical reduction below also gives a proof using the published ordinary census. [Problem 10, §5.4](https://arxiv.org/html/2610.27175v2#S5.SS4) · [Unconditional integer theorem](../../Unsolved/Papers/HadamardMod128.lean)

The [Python replay](hadamard_mod_128.py) checks all stored autocorrelations and all terms between different arrays. The [joined-array verifier](hadamard_mod_128_joined.py) can also construct each of the fifteen joined sign matrices and check every distinct row pair with `--full`.

From the repository root, these commands build the integer theorem, replay its Lean module and run the finite checks.

```sh
lake build Unsolved.Papers.HadamardMod128
lake env leanchecker -v Unsolved.Papers.HadamardMod128
python3 search/Wiki2/hadamard_mod_128.py
python3 search/Wiki2/hadamard_mod_128_periodic.py
python3 search/Wiki2/hadamard_mod_128_joined.py --full
```

## Filling a skew conference matrix with unequal cores

Put $r=(n-1)\bmod128$ and $b=1+(r^{-1}\bmod128)$, using least nonnegative residues. Thus $4\mid b$, $4\le b\le128$, and $br\equiv n$. Choose a real skew Hadamard matrix of order $b$. Subtract its identity to get a skew conference matrix $C$ with $CC^{\mathsf T}=(b-1)I$. All the skew orders in this range are known. [Đoković, introduction](https://arxiv.org/abs/2301.02751)

Suppose $n=u_1+\cdots+u_b$, each $u_i\equiv r$, and each $u_i+1$ is a positive order with a 128-modular Hadamard matrix. Normalize that matrix to have its first row and first column all ones and delete both, leaving a sign core $A_i$ of size $u_i$ with row sums and distinct-row products $-1$ modulo 128. Place $A_i$ on block diagonal $i$ and fill the $u_i$ by $u_j$ off-diagonal rectangle with the sign $C_{ij}$. Distinct rows in the same block have product $-1+n-u_i\equiv0$. Rows in different blocks $i,j$ have product
$$
-C_{ij}-C_{ji}+\sum_{k\ne i,j}u_k C_{ik}C_{jk}
\equiv r(CC^{\mathsf T})_{ij}=0.
$$
This also explains why the inner cores can have unequal sizes.

Take $b-1$ small cores, of which $j$ have size $r+128$ and the others have size $r$. Their ordinary Hadamard matrices have order at most 256. The final core requires a modular matrix of order $n-d-128j$, where $d=(b-1)r-1$. Thus $0\le j<b$ supplies several possible smaller orders. At residue zero use the all-ones matrix directly. For every other residue at a multiple of four, $d$ is a positive multiple of 128.

## Cyclic certificates

For length $s$, the replay encodes the negative positions of a sign sequence as a union of orbits of the $e$th powers in $(\mathbb Z/s)^\times$. The positive position zero is fixed. In increasing order of their least elements the remaining orbits correspond to the successive bits of a mask. Write $P_f(t)=\sum_x f(x)f(x+t)$.

* Four sequences of length $s$ whose autocorrelations sum to zero modulo 128 at every nonzero shift give order $4s$ by the Goethals–Seidel array. At order 2396, for example, length 599 permits two constant sequences, one sequence with one sign differing from the rest, and one quadratic-character sequence taking value one at zero. Their off-diagonal autocorrelations sum to $599+599+595-1=1792$. At order 2676, four masks for the orbits of squared units modulo 669 are $57,130,181,151$. [Goethals–Seidel array, Theorem 3](https://arxiv.org/html/2610.27175v2#S2)
* At order $4s+4$, the same sum must equal $-4$ modulo 128 to cancel the border contribution. We use the four-row border of Egan, Kotsireas, London and Ó Catháin. The correlation test handles the interior. The four border rows are mutually orthogonal by their displayed pattern. The final sixteen interior-to-border products depend only on the four signed row sums. The checker verifies all sixteen directly after choosing the signs of the four generators. This permits row sums differing from the ordinary normalization by a multiple of 32 when the border cancels that difference. [Bordered array, Theorem 5](https://arxiv.org/html/2610.27175v2#S2)
* A single oriented sequence of length $v\equiv1$ with row sum one and off-diagonal correlation $1-n$ supplies an increment $v-1$ for order $n$. Join its circulant matrix to the normalized core of an order-$n$ modular matrix, using all-ones off-diagonal rectangles. The three off-diagonal products are respectively $-1+v$, $-1+1$, and $(n-1)+(1-n)$. The replay verifies fifteen such increments. [Modular-design construction](https://arxiv.org/abs/1409.0148)

## A product-group matrix of order 6876

Take $G=C_3\times C_3\times C_{191}$. Write $j(c)=0$ for $c=0$, $j(c)=1$ for a nonzero quadratic residue modulo 191 and $j(c)=2$ otherwise. For $(a,b,c)\in G$, form the class index
$$ t=6\,\mathbf1_{a\ne0}+3\,\mathbf1_{b\ne0}+j(c). $$
The four masks are $3,181,1095,1067$. Each function takes value $+1$ at $t=0$. For $t>0$, its value is negative exactly when bit $t-1$ of its mask is set. The four row sums are $1339,761,195,195$. The replay verifies that the sum of their autocorrelations is divisible by 128 at every nonzero shift in $G$. The abelian-group Goethals–Seidel array, with reversal given by $x\mapsto-x$, has the required row Gram matrix. [Egan et al., Theorem 3 and its group-developed version in §3](https://arxiv.org/html/2610.27175v2#S3)

## Joining two Goethals–Seidel arrays

Let $M_u,M_v$ be the usual four-block Goethals–Seidel arrays over abelian groups of orders $u,v$. Let $R_u,R_v$ be their $4\times4$ matrices of block row sums. Use the Goethals–Seidel sign convention from Egan et al., Theorem 5, and set
$$
H=\begin{pmatrix}1&1&1&1\\-1&1&1&-1\\-1&-1&1&1\\-1&1&-1&1\end{pmatrix}.
$$
Put $M_u,M_v$ on the diagonal of a matrix of order $4(u+v)$. Its other blocks are $H\otimes J_{u,v}$ and $H\otimes J_{v,u}$. For the $u$-part require the sum of the four autocorrelations at every nonzero shift to be $-4v$ modulo 128. For the $v$-part require $-4u$. Because $HH^{\mathsf T}=4I$, the constant rectangles cancel precisely these terms in the two diagonal Gram blocks. Every entry in any one of the sixteen blocks of the cross Gram is the corresponding entry of $R_uH^{\mathsf T}+HR_v^{\mathsf T}$. This gives a certificate with four row sums on each side.

At order 5752, $u=551$ and $v=887$. For a prime $p$ use class labels $j_p(t)=0,1,2$ for zero, nonzero squares and nonsquares respectively. At length 551 take the negative sets from masks $(2,226,1,225)$ on classes $z=3j_{19}(t)+j_{29}(t)$. Class zero is positive, and bit $z-1$ selects a negative class. Negate the second and fourth sequences in full. At length 887 use the negative sets $Q,\{0\},Q,\{0\}$, where $Q$ is the set of nonzero squares. The respective ordered row sums are $(11,-1,11,-1)$ and $(1,117,1,117)$ modulo 128. The replay checks the two lists of cyclic correlations and every cross entry. An independent direct assembly of this matrix checked all 16,539,876 unordered pairs of distinct rows.

The search prescribed constant signs on multiplicative classes of each additive field factor. For a candidate split it enumerated the autocorrelation vectors, matched pairs of vectors to supply each four-term sum, then matched the four row sums across the two components. The proof only needs the resulting masks and integer Gram checks. At the last order 4348, for example, the groups are $(\mathbb F_{16},+)\times(\mathbb F_{11},+)$ and $C_{911}$. The multiplicative indices 3, 2 and 10 give a compact description of each word in the [certificate table](hadamard_mod_128_joined.py).

The complete joined-array certificate supplies fifteen orders. The two widths in each row add to one fourth of the order.

| Order | Widths | Order | Widths |
|---:|---:|---:|---:|
| 2876 | 280 + 439 | 3452 | 31 + 832 |
| 4076 | 91 + 928 | 4412 | 280 + 823 |
| 5708 | 1271 + 156 | 5752 | 551 + 887 |
| 5756 | 688 + 751 | 5948 | 436 + 1051 |
| 6236 | 86 + 1473 | 6268 | 208 + 1359 |
| 6476 | 1420 + 199 | 7132 | 912 + 871 |
| 7148 | 1030 + 757 | 7388 | 95 + 1752 |
| 4348 | 176 + 911 | | |

For the field factors in a mask, class zero denotes the zero element. In a prime field the remaining labels are $1+(j\bmod d)$ for the $j$th power of the least primitive root, with $d$ the index in the certificate. The fields of orders nine and sixteen use the explicitly enumerated multiplicative classes in their given polynomial bases. The group of order $p^a$ is additive $C_p^a$. Combine factor labels as mixed-radix digits (radices $d+1$). Class zero receives sign $+1$ and bit $i-1$ selects negative class $i$. Permute and orient the four functions to the stated row sums. The point, square and Singer negative sets used on a cyclic factor are given explicitly in the verifier. At 2876 the direct full-size test checked all 4,134,250 distinct row pairs. The three Singer sets in cyclic groups of orders 156, 757 and 871 come from [Dan Gordon's La Jolla difference-set repository](https://github.com/dmgordo/difference-sets).

The general two-array criterion is [proved in Lean](../../Unsolved/Papers/HadamardJoinedArrays.lean). Its two finite abelian groups may be different. A separate implementation reconstructed all fifteen joined matrices, using integer row masks and exact Hamming distances, and checked all 242,961,152 off-diagonal pairs. The product-group witness at 6876 passed a further 23,636,250 full row-pair checks.

## Finite and infinite ranges

The ordinary inputs in the replay are the positive existence assertions in Table 5 of the October survey, supplemented by ten orders in the November construction update. In the published comparison those ten orders are 2572, 3356, 3436, 3820, 4204, 5912, 6712, 6796, 8248 and 8696. The first ordinary census gap, 2396, is included in the modular certificates. [Egan et al., Table 5](https://arxiv.org/html/2610.27175v2#S4.T5) · [Kishan et al., census comparison and construction repository](https://generalised.si/research/hadamard-matrices)

In addition to the fifty-three cyclic quadruples, the product-group quadruple, the joined arrays and the two core constructions, the replay uses $J$, $J-2I$, and twofold or fourfold Hadamard tensor factors for residues $0,4,8,16$. Tensor doubling also transfers any previously certified smaller order. The replay verifies all 5000 positive multiples of four through 20000. For larger $n$ outside residue zero, take $j=0$. In each residue the replay checks that $0<d\le20000$ and $128\mid d$. Consequently $0<n-d<n$ and $4\mid n-d$, so strong induction supplies the smaller order and the unequal-core construction gives order $n$. Residue zero uses $J$.

One order motivating the joined-array construction was $2876=4\cdot719$. Here $719-1=2\cdot359$, so every nontrivial multiplier subgroup gives either one or two orbits on the nonzero elements. For a binary sequence constant on those orbits the only autocorrelations at nonzero shifts are $719$, $715$ and $-1$. Four such sequences would require $s(719+1)-4(b+1)\equiv0\pmod{128}$, with $0\le b\le s\le4$; direct substitution excludes each pair. Thus an unbordered cyclic search at this order must drop the assumption of a nontrivial common multiplier, or one can use a different construction. A bordered array with a wider border offers the latter option because it changes the group order. [Egan et al., Theorem 7](https://arxiv.org/html/2610.27175v2#S3)

Direct construction of all fifteen joined arrays verified each of their 242,961,152 unordered pairs of distinct rows modulo 128. Full-matrix multiplication also checked the earlier cyclic constructions at orders 2676, 3788 and 5996. A separate internal review checked the signs of the border and the unequal-core identity.

At modulus 64 the [same unequal-core recurrence](../../Unsolved/Papers/HadamardUnequalCores.lean) gives a shorter independent proof of the existence result announced by Eliahou. Excluding the four elementary residues, only 184 base orders are needed. The largest is 3004. The published ordinary census covers all but 2676, 2876 and 3004, and all three have explicit matrices above already at modulus 128. The replay checks the list. [Eliahou's announcement as recorded in the survey](https://arxiv.org/html/2610.27175v2#S5.SS4)

## The finite Lean reduction

The kernel proof uses one period per residue. When $8\mid n$, tensor doubling reduces the order to $n/2$. Otherwise $s=n\bmod128$ satisfies $s\equiv4\pmod8$. If $s=4$, use $J-2I$. For the remaining residues let $b-1$ be the inverse of $s-1$ between 1 and 127 and take $d=(b-1)(s-1)-1$. The sixteen pairs $(s,b)$ have $0<d\le7552$ and $128\mid d$. For $n>d$, take the normalized cores of $b-1$ matrices of order $s$ and one matrix of order $n-d$. Both orders are smaller than $n$. Every required outer skew matrix through order 128 is constructed in Lean. [All-order reduction](../../Unsolved/Papers/HadamardMod128Reduction.lean) · [Skew matrices](../../Unsolved/Papers/HadamardSmallSkew.lean)

For $n\le d$, the proof checks the base cases in each residue. They include the two classical Paley constructions and a Goethals–Seidel array with one Paley word and either one or three singleton negative signs across the other three words. The two sums of nonzero autocorrelations are $3q-5$ and $3q-13$. At order 6876, multiplication by 170 has two 95-element orbits on the nonzero residues modulo 191. The product-group proof checks their representatives and zero for every displacement in $C_3^2$. [Paley array](../../Unsolved/Papers/HadamardPaleyQuadruple.lean) · [Order 6876](../../Unsolved/Papers/HadamardMod128ProductSeed.lean)

The theorem `all_orders_of_census_integer` takes ordinary integer sign matrices at the orders in `ordinaryOrders`, with exact Gram matrices $sI$. It produces an integer sign matrix with Gram matrix congruent to $nI$ modulo 128 for each positive multiple of four. Of 246 candidate ordinary orders, two kernel-checked catalogues supply modular arrays for 156 and 26, leaving **64 ordinary inputs**, from 236 to 7252. Exactly one of those inputs, 3436, comes from the November additions. The ordinary census in the October survey covers the other 63. All modular-only seeds and all inductions are checked by the kernel. [Integer theorem and ordinary hypotheses](../../Unsolved/Papers/HadamardMod128Reduction.lean) · [Additional modular arrays](../../Unsolved/Papers/HadamardMod128Census.lean) · [Joined alternatives](../../Unsolved/Papers/HadamardMod128CensusJoined.lean)

## Discharging the final 64 inputs

The finite reduction needs a sign matrix orthogonal modulo 128 at each listed order. An ordinary Hadamard matrix is one way to supply that input. At 37 orders we constructed ordinary sign arrays from prior sequence data, including the Turyn-type system of length 34 at order 404. One four-row bordered modular array supplies order 2148. The other 26 orders use two cyclic four-block arrays joined along constant sign rectangles. For instance, the order-3436 construction joins groups of orders 42 and 817. Each compact certificate specifies the negative signs by orbits of a unit multiplier. The Python replay checks every shift and all sixteen cross-block products. Lean independently verifies the matrices and that the two catalogues cover the entire list. [Order-404 source](https://www.elixirpublishers.com/articles/1679553477_201404072.pdf) · [Ordinary and bordered certificates](../../Unsolved/Papers/HadamardMod128CensusExtra.lean) · [Paired cyclic certificates](../../Unsolved/Papers/HadamardMod128CensusPairs.lean) · [Paired-array replay](hadamard_mod_128_census_pairs.py)

The cyclic $(307,18,1)$ difference set at order 1916 and the $(57,8,1)$ set at order 7252 came from Dan Gordon’s tables. Their negative positions are included in the orbit codes and are verified from those codes. [La Jolla Difference Set Repository](https://github.com/dmgordo/difference-sets)

The theorem `HadamardMod128.problem_ten` takes only an order and a proof that four divides it. The converse for orders at least three is classical. For any three rows with entries $a,b,c$ in a given column, $1+ab+ac+bc$ is either zero or four. Summing over columns gives $n$ modulo four, since each pair of rows has inner product divisible by four. Orders one and two have ordinary examples. Thus `HadamardMod128.order_spectrum` also classifies all orders. [Classical necessity, Lee–Szöllősi §2](https://arxiv.org/abs/1307.1981) · [Formal order spectrum](../../Unsolved/Papers/HadamardMod128.lean)

Tensoring an $m$-modular matrix of order $n$ with an ordinary Hadamard matrix of order $k$ gives a $km$-modular matrix of order $kn$. In a product of two rows the sums factor. The first factor is zero on distinct ordinary rows and $k$ on equal ones. Hence for every $r\ge0$, modulus $128\cdot 2^r$ works at every order divisible by $4\cdot2^r$. In particular, modulus 256 works at every multiple of eight. [Classical doubling construction](https://morfismos.cinvestav.mx/sites/default/files/Upload/vol07-n2-2.pdf) · [Tensor scaling in Lean](../../Unsolved/Papers/HadamardTensorScale.lean)
