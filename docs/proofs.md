# Two questions on modular Hadamard matrices

For a positive integer $m$, an $m$-modular Hadamard matrix of order $n$ is an $n$ by $n$ matrix of signs with $HH^{\mathsf T}\equiv nI\pmod m$. Its distinct rows have inner products divisible by $m$.

## Problem 10 for modulus 128

A 128-modular Hadamard matrix exists at every positive order divisible by four. The induction uses several cores. If $u_i+1$ is an available order, deleting a normalized first row and column gives a core of size $u_i$. Use these cores as diagonal blocks. Fill each off-diagonal rectangle $(i,j)$ with the sign $C_{ij}$ from a skew conference matrix $C$. In two distinct block rows, the contributions from the two cores cancel because $C_{ij}+C_{ji}=0$. Choosing the $u_i$ in one residue class makes the remaining terms cancel by the orthogonality of the rows of $C$. Varying the core sizes gives the induction step. [Survey question](https://arxiv.org/html/2610.27175v2#S5.SS4) · [Reduction to finite cases](../Unsolved/Papers/HadamardMod128Reduction.lean)

The final reduction has 64 remaining starting orders. Two catalogues provide modular matrices for all 64, and Lean verifies their coverage and the induction. The endpoint, `HadamardMod128.problem_ten`, states the result for integer matrices with entries $+1$ or $-1$. [Lean theorem](../Unsolved/Papers/HadamardMod128.lean) · [First catalogue](../Unsolved/Papers/HadamardMod128CensusExtra.lean) · [Second catalogue](../Unsolved/Papers/HadamardMod128CensusPairs.lean)

## Kuperberg’s Conjecture 5.1

For each odd prime $p$ there is a threshold $N(p)$ such that an order $n\ge N(p)$ admits a $p$-modular Hadamard matrix exactly when $n$ is even or $n$ is a square modulo $p$. Zero counts as a square. [Original conjecture](https://arxiv.org/pdf/1409.0148#page=6) · [Lean theorem](../Unsolved/Papers/HadamardPrimeAsymptotic.lean)

The necessity for odd $n$ can be seen directly. Write $n=2a+1$. Taking determinants gives $(\det H)^2\equiv n^{2a+1}\pmod p$. If $p\nmid n$, division by $(n^a)^2$ exhibits $n$ as a square modulo $p$. If $p\mid n$, its residue is zero.

For sufficiency, the proof constructs starting matrices in the admissible residue classes and enlarges their orders along arithmetic progressions. One essential step supplies, for every odd prime $p$, a starting order that is two modulo four and a nonsquare modulo $p$. This allows the construction to reach even orders beyond the square classes. Lean combines the starting matrices and the progression results into a single threshold for each prime. [Residue-class argument](../Unsolved/Papers/HadamardPrimeClasses.lean) · [Nonsquare starting orders](../Unsolved/Papers/HadamardPrimeAsymptotic.lean)
