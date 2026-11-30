# Modular Hadamard matrices at every positive multiple of four

**Public prior work.** Kline’s Theorem B (21 November 2026) proves the all-orders statement at moduli 11 and 13. Those two rows below are known results. His Theorem C gives all sufficiently large multiples of four at every odd prime, so at 17, 19 and 23 the addition here is the finite range. [Kline, Theorems A–H](https://doi.org/10.5281/zenodo.24421216)

For each prime modulus $\ell=11,13,17,19,23$ and each positive multiple $n$ of four, there is a sign matrix $H$ of order $n$ with $HH^{\mathsf T}\equiv nI\pmod\ell$. This is an all-orders statement for each of the five moduli. Ordinary real Hadamard existence at individual seed orders is credited to the constructions below. The classical real Hadamard conjecture remains open.

| Modulus | Largest step preserving divisibility by four | Number of finite base orders required |
|---:|---:|---:|
| 11 | 1364 | 110 |
| 13 | 1300 | 100 |
| 17 | 2584 | 163 |
| 19 | 3952 | 317 |
| 23 | 4784 | 426 |

Run `python3 search/Wiki2/hadamard_small_prime_cover.py --details` to reproduce the residue-specific steps and check every base order. No external Python packages are required. The certificate uses published existence theorems for its ordinary real seeds.

## Residue steps

For $n\equiv0,4\pmod\ell$ respectively, use $J_n$ or $J_n-2I_n$. Doubling or quadrupling the latter using ordinary Hadamard tensor factors also covers $4\mid n$ with residues 8 and 16.

For other residues, normalize a known order-$n$ modular matrix and delete its first row and column. Its core has row sums and distinct-row products $-1$. If a square sign block $S$ of size $v\equiv1\pmod\ell$ has row sums one and distinct-row products $1-n$, join the two blocks diagonally with rectangular all-ones off-diagonal blocks. The resulting sign matrix has order $n+v-1$ and mutually orthogonal rows modulo $\ell$. Thus each such $S$ supplies an increment $d=v-1$ throughout the same residue. [Kuperberg's design construction](https://arxiv.org/abs/1409.0148)

Three choices suffice for the table.

* A skew ordinary Hadamard matrix of order $p+1$ and an ordinary Hadamard matrix of order $q+1$ provide an increment $pq-1$ in residue $q+1$ whenever $pq\equiv1\pmod\ell$. After simultaneous sign normalization of the skew matrix, delete its first row and column and set its diagonal to zero, giving $C$. Let $B$ be the negative normalized core of the inner matrix. The block $C\otimes J_q+I_p\otimes B$ has row sums one. Distinct-row products are $-q$ in different outer blocks and $(p-1)q-1$ in the same outer block. The ordinary skew matrices used here come from Paley, skew doubling, one directly specified order-36 array, or (for modulus 23) the established skew orders 52 and 76. The replay verifies its integer Gram and skew identities entry by entry. The modulus-23 seed replay also constructs order 76 explicitly. [Đoković, introduction](https://arxiv.org/abs/2301.02751) · [Lean construction and skew doubling](../../Unsolved/Papers/HadamardRealCoreExtension.lean) · [Paley](https://doi.org/10.1002/sapm1933121311)
* For an ordinary Hadamard matrix of order $t\equiv\pm1\pmod\ell$, the regular square of order $t^2$ has row sums $t$ and distinct-row products zero. Change its overall sign as needed. This supplies $t^2-1$ in residue one. [Regular-square identity](hadamard_prime_asymptotic.md)
* The point-hyperplane incidence matrix $D$ of $\mathrm{PG}(a,q)$ has parameters $v=1+\cdots+q^a$, $k=1+\cdots+q^{a-1}$, and $\lambda=1+\cdots+q^{a-2}$. If $v\equiv1$ and $k\equiv0$ or $1$, a suitable sign of $J-2D$ has row sums one and distinct-row products $v-4k+4\lambda$. This supplies $v-1$ in residue $4(k-\lambda)$. [Incidence counts in Lean](../../Unsolved/Papers/HadamardProjectiveDesign.lean)

Repeat a step $4/\gcd(4,d)$ times to obtain a period $D_r=\mathrm{lcm}(4,d)$ preserving divisibility by four in residue $r$. Intermediate orders need only be positive. For each residue outside the four elementary ones it now suffices to verify the orders $0<n\le D_r$ in that residue with $4\mid n$. For larger $n$, subtract $D_r$, use induction, and apply the step forward.

## Finite seeds

The verifier cites the ordinary real Hadamard census only through order 4784. It reads the complement of Table 5 restricted to this range and also credits the independently available real matrices of orders 2572, 3356, 3436, 3820 and 4204. In particular, the order-2572 real construction predates this certificate. For moduli 11 and 13, every ordinary real seed used can be chosen below order 1400. Real seed orders may also follow directly from the two standard Paley constructions. [Egan et al., Table 5](https://arxiv.org/html/2610.27175v2#S4.T5) · [Kishan et al., explicit matrices and Table 1](https://generalised.si/research/hadamard-matrices)

The finite recursion first accepts a published ordinary seed or a direct residue-zero or residue-four construction. It can then take tensor products of smaller certified orders or apply a residue step to a smaller positive order. Each lookup goes strictly down in the order. The final assertion checks the per-residue finite base sets above. The numerical proof is a Python certificate with published real-existence inputs. The reusable skew-core extension, Paley skew family and skew doubling have separate Lean proofs.

## The two remaining base orders modulo 23

After the ordinary seeds and progression steps, the modulus-23 finite window requires additional matrices of orders 4412 and 4748. The [matrix replay](hadamard_small_prime_cover_matrices.py) builds both entire matrices. It checks every unordered pair of distinct rows by signed Hamming distance. The following constructions also explain their certificates.

**Order 4412.** Work in the cyclic group of order 1102. Partition its nonzero elements into orbits under multiplication by squared units. Order the orbits by their least representatives. A mask assigns sign $-1$ to the orbits whose bits are set, and sign $+1$ elsewhere, including zero. The four decimal masks 41123, 69846, 104906, 84825 have row sums $2,0,0,0$ modulo 23. At each of the 1101 nonzero shifts, their four periodic autocorrelations sum to $-4$ modulo 23. The width-four bordered Goethals–Seidel array therefore gives order $4+4\cdot1102$. Both tests are replays with exact integers. [Egan et al., Theorem 5](https://arxiv.org/html/2610.27175v2#S2)

**Order 4748.** The nine nonzero fourth powers modulo 37 meet each nontrivial translate in two points. The circulant sign matrix $A$ negative on these residues has distinct-row product $37-4(9-2)=9$. With $J$ the order-37 all-ones matrix, the two-circulant array
$$
\begin{pmatrix} A&J\\-J&A^{\mathsf T}\end{pmatrix}
$$
has distinct-row products either zero or $9+37=46$. This gives order 74 modulo 23. Normalize and take cores of 72 ordinary order-28 matrices, three ordinary order-120 matrices and this order-74 modular matrix. The core sizes $u_i$ are all $4\pmod{23}$ and sum to $72\cdot27+3\cdot119+73=2374$.

Use these 76 cores as diagonal blocks. Fill the rectangle $(i,j)$ for $i\ne j$ with the sign $C_{ij}$ from an ordinary order-76 skew conference matrix $C$. Rows in the same block have product $-1+2374-u_i\equiv0$. Rows in different blocks have product $-C_{ij}-C_{ji}+\sum_{k\ne i,j}u_k C_{ik}C_{jk}\equiv4(CC^{\mathsf T})_{ij}=0$. Doubling gives order 4748. The replay explicitly constructs all three ordinary component matrices, verifies their integer Gram identities, and checks the final modular Gram. The same unequal-size block construction is discussed in the [modulus-128 note](hadamard_mod_128.md).
