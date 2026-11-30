# Odd orders modulo nine

For every odd order $n\ge1232$, a sign matrix $H$ satisfying
$HH^t\equiv nI\pmod9$ exists exactly when $n\bmod9\in\{0,1,4,7\}$.
The earlier construction gave 15,984 for either parity. At odd orders the 109-point extension lowers the sufficient bound to 1,232. Optimality at odd orders is open here.
For small orders, Marrero–Butson already ruled out 19, and Kuperberg's
small-order determinant test rules out 25 (its discriminant is 618768,
strictly between $786^2$ and $787^2$). We do not give a complete list of
small exceptions. [Marrero–Butson, Theorems 2.3 and 3.1](https://doi.org/10.4153/CJM-1972-114-7) · [Kuperberg, Theorem 6.1](https://arxiv.org/abs/1409.0148)

For $n\equiv0,4\pmod9$, take $J$ and $J-2I$ respectively. In the
remaining unit classes reducing the determinant equation modulo three
forces $n\equiv1\pmod3$ when $n$ is odd. If $3\mid n$ and
$9\nmid n$, then $HH^t=3U$ with $U\equiv(n/3)I\pmod3$.
Thus $v_3((\det H)^2)=n$, which excludes odd $n$.

## The six odd progressions

For every $b\equiv4\pmod9$, the elementary matrices $J-2I$ at orders 13 and $b$ give a 9-modular matrix of order $13b$ by tensor product. The 109-point extension increases each such order by 108. Six elementary seeds suffice:

| $b$ | Seed $13b$ | Residue modulo 108 |
|---:|---:|---:|
| 13 | 169 | 61 |
| 31 | 403 | 79 |
| 49 | 637 | 97 |
| 67 | 871 | 7 |
| 85 | 1105 | 25 |
| 103 | 1339 | 43 |

These residues exhaust the odd orders congruent to seven modulo nine. The largest last value below its own seed is $1339-108=1231$. Thus all such orders above 1231 have a construction. The other admissible classes have the earlier elementary or regular-square proofs. This gives the equivalence at every odd order from 1,232 without making a negative claim at 1,231. Run `lake build Unsolved.Papers.HadamardModNineOddCutoff` for the kernel check. [109-point block](hadamard_mod_18_exact.md#the-109-point-extension-block) · [Odd-order equivalence](../../Unsolved/Papers/HadamardModNineOddCutoff.lean)

## A cyclic modular design for the class seven

In the additive group of order 1333, take the union $A$ of the orbits
of $2,3,5,29,31$ under multiplication by nine. They have lengths
$105,105,105,105,21$. Make a sign matrix from the cyclic translates
of the word with negative positions $A$. Its row sum is
$1333-2\cdot441\equiv1\pmod9$. For nonzero $s$, the intersection
$|A\cap(A+s)|$ takes the three values $140,149,266$ at respectively
$882,420,30$ shifts. Consequently every off-diagonal row product is
$1333-4(441-|A\cap(A+s)|)\equiv3\pmod9$. The search tested unions
of multiplicative orbits; the certificate only requires the five
specified orbits. [Independent enumeration](hadamard_mod_9_odd.py) ·
[Kernel-checked orbit certificate](../../Unsolved/Papers/HadamardModNineOdd.lean)

Given an existing matrix of order $N\equiv7\pmod9$, normalize its first
row and column and remove them. Join this core to the cyclic matrix
using all-one off-diagonal rectangles. The old core has row sum and
off-diagonal product both $-1$. The new block has size one, row sum one
and off-diagonal product $1-N$ modulo nine. All unequal rows are
orthogonal in the joined matrix. This is the signed form of the modular
design construction of Lee–Szöllősi and Kuperberg, and adds 1332 to
the order. [Lee–Szöllősi](https://arxiv.org/abs/1307.1981) · [Kuperberg, Lemma 4.4](https://arxiv.org/abs/1409.0148)

At arbitrary $n\equiv7\pmod9$, write $j$ for the least residue of
$11n$ modulo 13. Since $1332\cdot11\equiv1\pmod{13}$ and $0\le j\le12$,
when $n\ge12\cdot1332$ the quotient $u=(n-1332j)/13$ is a positive
integer congruent to four modulo nine. Tensor the elementary matrices
of orders 13 and $u$, then apply the cyclic extension $j$ times.

## The class one

The negative regular square of the ordinary order-eight Paley matrix
has size 64, row sum $-8$ and off-diagonal product zero. The same joining
calculation adds 63 to every order congruent to one modulo nine.
Given $n\ge189$ in this class, subtract 63 at most three times until the
remaining order is divisible by four. Every such order already has a
36-modular matrix. [Regular square](../../Unsolved/Papers/HadamardRegularSquare.lean) ·
[All multiples of four](hadamard_mod_36.md)
