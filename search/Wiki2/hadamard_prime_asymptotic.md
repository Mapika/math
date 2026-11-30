# Asymptotic existence of modular Hadamard matrices at every odd prime

**Public prior work.** Kline’s Theorem D proves the same criterion, including zero as a square, for primes outside 1 modulo 8. His §7 also gives partial progress in the remaining class. The all-prime result here completes that class. [Kline, Theorems A–H](https://doi.org/10.5281/zenodo.24421216)

**Theorem (Lean-verified research draft).** For every odd prime $\ell$ there exists
$N_\ell$ such that for every $n\ge N_\ell$ an integer sign matrix
satisfying $HH^{\mathsf T}\equiv nI\pmod\ell$ exists if and only if
$n$ is even or $n$ is a square modulo $\ell$, including zero.
Lean verifies this integer-matrix formulation of Kuperberg's Conjecture
5.1. The threshold depends on the modulus. External review and
confirmation of priority are pending.
[Kuperberg, §5](https://doi.org/10.1002/jcd.21522) ·
[Prior-art register](../../HADAMARD-REVIEW.md)

Write $\operatorname{MH}(n,\ell)$ for such a matrix. Necessity follows
from $(\det H)^2\equiv n^n$. For odd $n$ prime to $\ell$, division by
the square $n^{n-1}$ shows that $n$ is a square in $\mathbb F_\ell$.
At multiples of $\ell$ the all-ones matrix works. All subsequent
residue calculations use $\mathbb F_\ell$.

## Propagating a seed through a progression

If $S$ is a square sign matrix of order $v\equiv1$, with row sums one
and distinct-row products $1-n$, it extends a solution of order $n$
to order $n+v-1$. To see this, normalize the first row and column
of the seed to ones and delete both. The remaining core has row sums
and distinct-row products $-1$. Put the core and $S$ on the diagonal
of a block matrix with all-ones off-diagonal blocks. The three kinds
of distinct-row products are $-1+v$, $-1+1$ and $(n-1)+(1-n)$.
The criterion depends only on the seed order modulo $\ell$.
[Kuperberg's design extension](https://arxiv.org/abs/1409.0148)

Fix $r\ne0,1$. Choose primes $p,q\equiv3\pmod4$ satisfying
$q\equiv r-1$ and $p\equiv(r-1)^{-1}$ modulo $\ell$. Dirichlet's
theorem applies by the Chinese remainder theorem. The two-character
construction $C_p\otimes J_q+I_p\otimes(C_q+I_q)$ has row sums one.
Its distinct-row products are $-q$ in different outer blocks and
$q(p-1)-1$ in the same outer block. Since $pq\equiv1$, both equal
$1-r$. This gives a positive increment $4\ell a=pq-1$.
[Character calculation](#two-quadratic-characters-give-the-required-block) ·
[Dirichlet's theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/PrimesInAP.html)

A second such increment $4\ell b=PQ-1$ can be chosen with
$\gcd(a,b)=1$. Impose the same congruences on $P,Q$ modulo $\ell$.
For every odd prime $h\mid a$ other than $\ell$, impose
$P\equiv1$ and $Q\equiv-1\pmod h$. At $\ell$ choose unit lifts of
the two prescribed residues to $\ell^2$ whose product differs from
one there. At two choose $P\equiv3$ and $Q\equiv7\pmod8$, so
$PQ-1\equiv4\pmod8$. All prescribed residues are units, and the
moduli for different primes are coprime. Dirichlet supplies both
primes. Every prime divisor of $a$ is therefore excluded from $b$.
Every sufficiently large nonnegative integer is a nonnegative
combination of $a,b$ (reduce modulo $a$ using multiples of $b$).
One seed in a class modulo $4\ell$ consequently fills every
sufficiently large order of that class.

At residue $r=1$ there is a different pair of increments that works
across all four classes modulo four. For any real Hadamard matrix $H$
of order $t$, put
$$
 R_{(i,j),(a,b)}=H_{ij}H_{ia}H_{ab}H_{jb}.
$$
This is $H\otimes H$ signed on rows and columns and thus has Gram
$t^2I$. Its row sums are $t$, since $HHH^{\mathsf T}=tH$.
Choose a prime $s\equiv3\pmod4$ with $s\equiv-2\pmod\ell$ and let
$t=s+1$. Paley's real Hadamard matrix has this order. Then $-R$ has
row sums one, distinct-row products zero and order $t^2\equiv1$.
It supplies the increment $\ell a=t^2-1$. Here $a$ is odd.
Choose a second prime $s'$ with the same residue modulo four,
$s'\equiv-2+\ell\pmod{\ell^2}$, and
$s'\equiv-1\pmod h$ at each prime $h\mid a$ with $h\ne\ell$.
With $t'=s'+1$, the positive integer $b=(t'^2-1)/\ell$ is
coprime to $a$. At $h\ne\ell$ its numerator is $-1$ modulo $h$,
and at $\ell$ its numerator has valuation one since $\ell$ is odd.
Starting from the order-one matrix, the two increments reach every
sufficiently large order $1\pmod\ell$.
[Paley's construction](https://doi.org/10.1002/sapm1933121311)

## Seeds for multiples of four and odd orders

For $r\ne0,1$, choose a prime $s\equiv3\pmod4$ with $s\equiv r-1$
modulo $\ell$. The Paley matrix of order $s+1$ gives the required
seed at $0\pmod4$. Residues zero and one were already covered.

For a nonzero square residue $r$, fix a square root and choose an odd
prime $t$ congruent to it modulo $\ell$, with $t>\ell$. Let $G$ be
the additive group of $\mathbb F_t^2$. Its $t+1$ directions are the
one-dimensional linear subspaces $L$. Choose signs $s_L$ with sum
$\sigma=1-\ell$. This is possible since $t+1$ is even and exceeds
$|1-\ell|$. Put $f(0)=1$, and $f(x)=s_L$ for the unique direction
through $x\ne0$. In the group algebra $\mathbb F_\ell[G]$, let $[A]$
denote the sum of the elements of $A$. The signed sum for $f$ is
$F=\sum_L s_L[L]$, since its coefficient at zero is $\sigma\equiv1$.
We have $[L]^2=t[L]$, $[L][M]=[G]$ for $L\ne M$, and
$\sum_L[L]=[G]+t[0]$. Hence
$$
 F^2=t\sum_L[L]+(\sigma^2-(t+1))[G]=t^2[0].
$$
Because $f(-x)=f(x)$ this is precisely the Gram identity for the
translation matrix $H_{x,y}=f(y-x)$. Its order $t^2$ is $1\pmod4$
and has residue $r$. An order $3\pmod4$ seed follows by tensoring
the analogous odd square seed of residue $r/4$ with $J_u-2I_u$,
where $u\equiv3\pmod4$ and $u\equiv4\pmod\ell$. The latter has
distinct-row product $u-4\equiv0$. Tensor products multiply the Gram
scalars and the orders. The propagation argument now covers all
admissible odd orders outside a finite set.

## Seeds for orders congruent to two modulo four

For nonzero $r$ with $r/2$ square, double an odd seed of residue $r/2$
using the order-two real Hadamard matrix. One additional seed of order
$L\equiv2\pmod4$ with $L/2$ a nonzero nonsquare is enough for every
other nonzero residue. Indeed, if $r/2$ is also a nonsquare, then
$r/L$ is square, and tensoring with an odd seed of residue $r/L$ gives
order $2\pmod4$ and residue $r$.

* If $\ell\equiv3,5\pmod8$, choose $L\equiv2\pmod4$, $L\equiv4\pmod\ell$.
  The matrix $J_L-2I_L$ works and $L/2\equiv2$ is a nonsquare.
* If $\ell\equiv7\pmod8$, choose a prime $t\equiv1\pmod4$,
  $t\equiv-1\pmod\ell$. The complement of point-line incidence in
  $\mathrm{PG}(2,t)$ has size $v=t^2+t+1$, row size $k=t^2$
  and pair intersection $\lambda=t^2-t$. Thus $v\equiv3\pmod4$,
  while $(v,k,\lambda)\equiv(1,1,2)\pmod\ell$. The matrix twice
  this complement minus $J$ has row sums $2k-v\equiv1$ and
  distinct-row products $v-4k+4\lambda\equiv5$. Apply the extension
  once to a multiple-of-four Paley seed in residue $-4$ (here
  $-4\ne0,1$). The result has order $L\equiv2\pmod4$ and
  $L/2\equiv-2$, a nonsquare.
* If $\ell\equiv1\pmod8$, the construction below supplies an order
  $L\equiv2\pmod4$ of nonsquare residue. Since two is square,
  $L/2$ is a nonsquare as required.

There are only $4\ell$ residue classes. Taking the maximum of the
finitely many thresholds supplied by propagation proves the theorem
once the last seed is established.

## A nonsquare seed for primes congruent to one modulo eight

Fix a prime $\ell\equiv1\pmod8$. We construct a sign matrix of order
$n\equiv2\pmod4$, with $n$ a quadratic nonresidue modulo $\ell$,
whose Gram matrix is $nI$ modulo $\ell$. Tensoring with the line-direction
seeds of odd square order adjusts this to any prescribed nonsquare residue.

**Choice of a field element.** Let $N=\ell-1$, let $\chi$ be the quadratic
character of $\mathbb F_\ell$, and extend all multiplicative characters,
including the principal character, by zero at zero. Some primitive root
$c$ has $\chi(2-c)=1$.

Here are the details of the estimate. On $\mathbb F_\ell^\times$ the
primitive-root indicator is
$$
 \frac{\varphi(N)}{N}\sum_{d\mid N}\frac{\mu(d)}{\varphi(d)}
          \sum_{\operatorname{ord}\psi=d}\psi(x).
$$
Indeed, the inner expression expands as a product over the primes dividing
$N$. For $x=g^a$ a factor is zero if its prime divides $a$, and is
$p/(p-1)$ otherwise. Let $S=\sum_{c\text{ primitive}}\chi(2-c)$.
The principal term in this formula has absolute value one. For any other
character, substitution $x=2u$ gives a unit multiple of the Jacobi sum
$J(\psi,\chi)=\sum_u\psi(u)\chi(1-u)$, of absolute value at most
$\sqrt\ell$. To check the bound directly, expand the norm square, writing
the two summation variables as $ty,y$. The inner sum for $t=1$ is
$\ell-2$. For $t\ne0,1$, the fractional linear map
$y\mapsto(1-ty)/(1-y)$ takes the projective line with
$0,1,\infty$ removed bijectively onto the complement of
$1,\infty,t$. Its character sum is therefore $-1-\chi(t)$.
Consequently the squared norm is $\ell$ if $\psi\chi$ is nontrivial and
one otherwise. There are $\varphi(d)$ characters of exact order $d$.
It follows that
$$
 |S|\le\frac{\varphi(N)}N\{1+(2^{\omega(N)}-1)\sqrt\ell\}<\varphi(N).
$$
For the strict inequality observe that $4^{\omega(N)}\le N$:
the factor at two contributes at least eight, absorbing the deficit at
three if present, and all remaining prime powers are at least five.
Putting $W=2^{\omega(N)}\le\sqrt{\ell-1}$, we have
$1+(W-1)\sqrt\ell<1+\ell-\sqrt\ell<\ell-1$. Every primitive root
is a nonsquare, and $2$ is square since $\ell\equiv1\pmod8$.
No summand in $S$ vanishes. If none were positive, then
$S=-\varphi(N)$, contrary to the bound.

There is also a published route to this auxiliary primitive-root fact.
Apply Booker, Cohen, Sutherland and Trudgian's Theorem 1 to the
polynomial $2-X^2$, of discriminant eight. Outside their explicit
exception list it takes a primitive value $c$ at a primitive argument
$g$, giving $2-c=g^2$. The only primes $1\pmod8$ in their list are
41 and 73. At 41 take $(c,g)=(6,18)$, and at 73 take $(5,17)$.
One checks $6^{20}=-1$ and $6^8=10$ modulo 41,
and $5^{36}=-1$ and $5^{24}=8$ modulo 73. The two square identities
follow by direct multiplication. The Lean proof uses the character
estimate above.
[Booker, Cohen, Sutherland and Trudgian, Theorem 1](https://doi.org/10.1090/mcom/3390)

**A design with zero signed row sum.** Choose a positive even $d$ with
$c^d=(2-c)^{-1}$, possible because the squares are exactly the even powers
of $c$. Choose an odd prime $t\equiv c\pmod\ell$ by Dirichlet's theorem.
The points and hyperplanes of $\mathrm{PG}(d,t)$ give a square incidence
matrix $A$ of odd size $v=1+t+\cdots+t^d$ and constant row and column
sum $k=1+t+\cdots+t^{d-1}$. Distinct rows meet in
$\lambda=1+t+\cdots+t^{d-2}$ columns. Over $\mathbb F_\ell$,
$$
 k=\frac{c^d-1}{c-1}=\frac1{2-c}=c^d,\qquad
 v=2k,\qquad v-1=\frac{c}{2-c}.
$$
Thus $v\ne0$, and $v-1$ is a nonzero nonsquare. Write
$Q=J_v-2A$. Its entries are signs and its row and column sums vanish in
$\mathbb F_\ell$. The constant intersections give $QQ^{\mathsf T}=aI+bJ_v$.
The diagonal and row sums give $a+b=v$ and $a+bv=0$, so
$$
 QQ^{\mathsf T}=\frac{v^2}{v-1}I-\frac{v}{v-1}J_v.
$$

**Conference block.** By Dirichlet and the Chinese remainder theorem choose a
prime $q\equiv1\pmod4$ with $q\equiv(v-1)^{-1}\pmod\ell$.
Let $C$ be the Paley conference matrix of order $q+1$. Its diagonal is
zero, its other entries are signs, and $CC^{\mathsf T}=qI$.
An explicit choice borders the matrix $(\chi_q(i-j))_{i,j\in\mathbb F_q}$
by ones and a zero corner. The row sums of this character matrix vanish
and distinct rows have inner product $-1$ by quadratic-character correlation.
The integer matrix
$$
                M=C\otimes J_v+I_{q+1}\otimes Q
$$
has sign entries because the two summands occupy disjoint block positions.
Modulo $\ell$ the mixed Gram terms vanish by the zero signed row sums and
$$
 MM^{\mathsf T}=I_{q+1}\otimes(qvJ_v+QQ^{\mathsf T})
        =\frac{v^2}{v-1}I=(q+1)vI.
$$
Since $v$ is odd, the order $(q+1)v$ is two modulo four. Its residue has
quadratic character $\chi(v-1)=-1$. For example, at $\ell=17$ one may take
$c=t=3,d=8,v=9841,q=113$, giving order $1121874\equiv10\pmod{17}$.

The character estimate uses the standard primitive-element indicator and
Jacobi sum. The finite-field conference matrices are Paley's. Eliahou's
recent 2026 paper advances the modulus-64 problem. Kuperberg's Conjecture
5.1 concerns sufficiency of the odd-prime necessary condition up to finite
exceptions. [Primitive-element indicator](https://www.sciencedirect.com/science/article/pii/S1071579721001052) ·
[Paley's construction](https://doi.org/10.1002/sapm1933121311) ·
[Kuperberg, §5](https://arxiv.org/abs/1409.0148) ·
[Eliahou (2026)](https://doi.org/10.1007/s10801-026-01544-5)


## Formal verification

From the repository root run

```sh
lake build Unsolved.Papers.HadamardPrimeAsymptotic
```

The final theorem checks the complete equivalence for every odd prime
over actual integer sign matrices. Its reported axioms are
`propext`, `Classical.choice` and `Quot.sound`.
[Integer theorem](../../Unsolved/Papers/HadamardPrimeAsymptotic.lean)

| Construction | Lean result |
|---|---|
| Integer Gram congruence and extension at every modulus | [Normalized cores and the two prime-character step](../../Unsolved/Papers/HadamardModularExtension.lean) |
| Regular square from a Paley seed | [Signed Kronecker square and row sums](../../Unsolved/Papers/HadamardRegularSquare.lean) |
| Signed directions of an affine plane | [Sign entries and every Gram entry](../../Unsolved/Papers/HadamardLineDirections.lean) |
| Bordered Paley matrix and a symmetric incidence design | [Conference block and its Gram identity](../../Unsolved/Papers/HadamardConferenceBlock.lean) |
| Two coprime increments | [Explicit conductor and uniform bound for finitely many classes](../../Unsolved/Papers/HadamardSemigroup.lean) |

The remaining steps have their own certificates.

| Step | Lean result |
|---|---|
| Select coprime increments using Dirichlet's theorem | [Prime selection](../../Unsolved/Papers/HadamardCoprimeSteps.lean) and [residue one](../../Unsolved/Papers/HadamardResidueOne.lean) |
| Realize a prescribed square residue | [Affine-plane seed](../../Unsolved/Papers/HadamardSquareSeed.lean) |
| Count the points, hyperplanes and intersections in the actual projective space | [Incidence matrix](../../Unsolved/Papers/HadamardProjectiveDesign.lean) |
| Produce a primitive element with a nonzero square shift | [Primitive-character sieve](../../Unsolved/Papers/HadamardPrimitiveRoot.lean) and [shifted Jacobi bound](../../Unsolved/Papers/HadamardShiftedJacobi.lean) |
| Supply every even nonsquare class | [Projective seed](../../Unsolved/Papers/HadamardPrimitiveProjectiveSeed.lean) and [other prime classes](../../Unsolved/Papers/HadamardEvenSeed.lean) |
| Prove necessity and combine the existence results | [Determinant](../../Unsolved/Papers/HadamardModularSeeds.lean), [seed propagation](../../Unsolved/Papers/HadamardSeedPropagation.lean) and [class assembly](../../Unsolved/Papers/HadamardPrimeClasses.lean) |

## All odd prime powers and four times an odd prime power

Fix an odd prime $p$ and $e\ge1$. There exists $B(p,e)$ such that every
multiple of four $n\ge B(p,e)$ admits an integer sign matrix $H$ with
$HH^{\mathsf T}\equiv nI\pmod{4p^e}$. The same matrix works modulo each
divisor of $4p^e$. Specializing to $p=3,e=2$, for example, gives moduli
9, 18 and 36. The proof allows the threshold to vary with $p$ and $e$.

Put $m=p^e$. If $p\nmid n-1$, the predecessor $n-1$ is a unit modulo
$4m$, since $4\mid n$. The existing construction at unit predecessors
gives all sufficiently large orders in these classes. It chooses two
increments from prime character tables and applies the two-generator
numerical semigroup theorem. [Unit-predecessor theorem](../../Unsolved/Papers/HadamardUnitClasses.lean)

Suppose now that $n=4k\equiv1\pmod p$. At half the order the predecessor
$2k-1$ is a unit modulo $m$, since $2(2k-1)\equiv-1\pmod p$.
For any fixed odd modulus, a single matrix at order $s$ with unit
predecessor gives all sufficiently large orders in the same class
modulo $4m$. The Chinese remainder theorem allows the two Paley primes
in each step to be $3\bmod4$ independently of their residues modulo $m$.
Taking a maximum over the finitely many classes gives one threshold.
[Odd-modulus propagation and seed selection](../../Unsolved/Papers/HadamardOddUnitPropagation.lean)

It remains to construct a seed congruent to $2k\pmod{4m}$. If $k$ is
even, Dirichlet's theorem supplies a prime $q\equiv2k-1\pmod{4m}$.
The ordinary Paley matrix of order $q+1$ gives the seed. If $k$ is
odd, put $x=4k$ and $j=(p^e-1)/2$. Since $x\equiv1\pmod p$, the
lifting-the-exponent lemma gives $x^{p^e}\equiv1\pmod m$. Therefore
$w=2kx^j$ is a unit and $w^2=kx^{p^e}\equiv k\pmod m$. Choose
an odd prime $t>m$ congruent to $w\pmod m$. The affine-plane
construction gives an $m$-modular matrix at order $t^2$. Tensoring
it with the ordinary order-two matrix gives a seed of order $2t^2$.
This is $2\bmod4$ and $2k\bmod m$, as required.
[Affine-plane square seed](../../Unsolved/Papers/HadamardSquareSeed.lean)

At the even order $2k$, every inner product of two sign rows is even.
Orthogonality modulo $m$ therefore gives orthogonality modulo $2m$.
Tensoring with the ordinary order-two matrix once more gives a matrix
of order $4k$ modulo $4m$. This establishes the integer statement in
Lean from the prime, exponent and order hypotheses. [Formal theorem](../../Unsolved/Papers/HadamardPrimePowerAsymptotic.lean) · [Tensor scaling](../../Unsolved/Papers/HadamardTensorScale.lean)

Eliahou's 2025 account summarizes the earlier small-modulus constructions.
Marrero and Butson already proved the modulus-12 case at every multiple
of four. Kuperberg's conjecture concerns prime moduli. We found no earlier general
asymptotic result for $4p^e$ in the sources and searches recorded on
26 November 2026. External review and priority confirmation are pending.
[Marrero and Butson](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/modular-hadamard-matrices-and-related-designs-ii/79970472DCFD720CA7CCD08BB22FCA4F) · [Eliahou](https://ajc.maths.uq.edu.au/pdf/93/ajc_v93_p422.pdf) · [Kuperberg](https://arxiv.org/abs/1409.0148) · [Research register](../../HADAMARD-REVIEW.md)

## Coprime quarter-orders at every odd modulus

**Theorem.** For every fixed odd positive integer $m$ there is a threshold $B(m)$ such that for every $k\ge B(m)$ coprime to $m$, some integer sign matrix of order $4k$ satisfies $HH^{\mathsf T}\equiv4k I\pmod{4m}$. This includes quarter-orders that are nonsquares at any selection of the odd primes dividing $m$. The bound is allowed to depend on the modulus. For $m=1$ the elementary matrices already suffice. At other odd $m$ the proof uses the unit-square order theorem at modulus $m$ and two classical Paley constructions. [Unit-square order theorem](../../Unsolved/Papers/HadamardOddCompositeSquares.lean) · [Paley's constructions](https://doi.org/10.1002/sapm1933121311) · [Composite-modulus background](https://doi.org/10.1016/j.disc.2005.02.021)

Fix a unit residue $a\bmod m$. Choose an odd prime $q\equiv a^{-1}\pmod m$ using Dirichlet's theorem and, for example, $q\equiv1\pmod4$. Put $d=4m\varphi(4m)$ and $K=1+q+\cdots+q^{d-1}$. Grouping the terms into $4m$ full periods gives $K\equiv0\pmod{4m}$ even when $q-1$ is a zero divisor. Also $q^{d-1}\equiv q^{-1}\pmod{4m}$. Points and hyperplanes of $\mathrm{PG}(d,q)$ give an incidence matrix of order $v=1+qK$, row sum $K$, and pair intersection $K-q^{d-1}$. Its signed form $J-2D$ consequently has order $1$, row sum $1$, and distinct-row product $1-4a$, all modulo $4m$. The signed design extension increases the order by $v-1$ at every positive order congruent to $4a\bmod{4m}$. Write $v-1=4t$; $t$ is positive and divisible by $m$. [Projective incidence proof](../../Unsolved/Papers/HadamardProjectiveDesign.lean) · [Signed extension](../../Unsolved/Papers/HadamardModularExtension.lean)

We claim there is an odd $b$ coprime to $t$ such that $4b$ has an ordinary Hadamard matrix and $b\equiv a s^2\pmod m$ for some unit $s$. Seek a prime $Q=e b-1$ with $e=4$ (Paley type I, order $Q+1$) or $e=2$ (type II, order $2(Q+1)$). If $3\mid m$, choose $e$ so $ea\ne1\bmod 3$; the two possible values of $e$ represent the two units modulo three. When $3\nmid m$ either choice suffices.

For each $p^\nu\parallel m$ choose a unit $s_p\bmod p$ so that $e a s_p^2\ne1\bmod p$. At $p=3$ the choice just made suffices. At every $p\ge5$, the coset $a(\mathbb F_p^\times)^2$ has at least two elements, so one can avoid $e^{-1}$. Lift $s_p$ to an integer and prescribe $b\equiv a s_p^2\bmod p^\nu$. At each odd prime $p\mid t$ with $p\nmid m$, prescribe $b$ to avoid $0$ and $e^{-1}$ modulo $p$. At two prescribe $b$ odd. The Chinese remainder theorem gives a class $b\equiv b_0\bmod L$ satisfying these conditions, and a unit $s\bmod m$ combining the individual $s_p$. The prime progression $Q\equiv eb_0-1\bmod eL$ is coprime to its modulus. A positive prime in this progression gives an integer $b=(Q+1)/e$ with all the required conditions. In type II the oddness of $b$ gives $Q\equiv1\bmod4$; in type I one always has $Q\equiv3\bmod4$. This construction accommodates the exceptional small prime three regardless of the chosen residue $a$.

Now let $k\equiv a\bmod m$ be large. Because $(b,t)=1$, there is $0\le j<b$ such that $k-jt=b i$. For $k$ sufficiently large $i$ exceeds the threshold in the unit-square theorem, since $j$ is bounded independently of $k$. As $m\mid t$, the residue of $i$ is $a/b=s^{-2}\bmod m$. An $m$-modular matrix at order $i$ tensored with the ordinary matrix at $4b$ gives a $4bm$-modular matrix at order $4bi$, hence a $4m$-modular one there. All $j$ steps of size $4t$ preserve the residue $4a\bmod{4m}$ and give the desired order $4k$. Taking the maximum of the thresholds over the finitely many unit classes proves the theorem. [Tensor scaling](../../Unsolved/Papers/HadamardTensorScale.lean)

Kuperberg's conjecture addresses prime moduli. The earlier prime-power argument handles some nonunit quarter-orders as well. The present theorem covers unit quarter-orders simultaneously at all prime-power factors of an arbitrary fixed odd modulus. [Kuperberg](https://arxiv.org/abs/1409.0148) · [Eliahou](https://ajc.maths.uq.edu.au/pdf/93/ajc_v93_p422.pdf) · [Research register](../../HADAMARD-REVIEW.md)

Lean verifies the ordinary Paley seed selection, the projective increment, the uniform threshold and the integer Gram congruence using only its standard axioms. The formal assembly uses the equivalent two-generator Frobenius bound to ensure a sufficiently large quotient order. Run `lake build Unsolved.Papers.HadamardCoprimeQuarter` to reproduce the theorem. [Local Paley choice](../../Unsolved/Papers/HadamardPaleyUnitSeed.lean) · [Projective step](../../Unsolved/Papers/HadamardOddCompositeSquares.lean) · [Full integer theorem](../../Unsolved/Papers/HadamardCoprimeQuarter.lean)

## Products of two odd primes

Fix odd primes $p,q$. Every sufficiently large multiple of four admits an integer sign matrix whose distinct rows have inner products divisible by $4pq$. The same matrix works simultaneously at every divisor of $4pq$. The previous prime-power proof covers $p=q$. For distinct primes the coprime quarter-order theorem and the unit-predecessor theorem leave only the cases $p\mid k$, $4k\equiv1\pmod q$ at order $4k$, and their reversals. In either such case $2k-1$ is a unit modulo $pq$. It suffices to seed the half-order class $2k\bmod 4pq$. [Integer theorem](../../Unsolved/Papers/HadamardTwoPrimes.lean) · [Propagation from a single seed at the half-order](../../Unsolved/Papers/HadamardOddUnitPropagation.lean)

For even $k$, an ordinary Paley matrix supplies the seed. For odd $k$, let $P$ be a power of $p$ exceeding $pq$. Choose an odd prime $t>pq$ satisfying $2Pt\equiv1\pmod q$ by Dirichlet's theorem. The affine-plane construction at field sizes $P$ and $t$ gives $pq$-modular matrices of orders $P^2$ and $t^2$. Their tensor product has odd order $s=(Pt)^2$. It satisfies $s\equiv0\pmod p$ and $s\equiv 1/4\equiv k\pmod q$. Tensoring with the order-two matrix gives a seed of order $2s\equiv2k\pmod{4pq}$. The half-order propagation theorem now gives all sufficiently large $2k$ in the required classes. At an even order, orthogonality modulo the odd number $pq$ implies orthogonality modulo $2pq$ by parity. Tensoring once more with the order-two matrix gives modulus $4pq$. Run `lake build Unsolved.Papers.HadamardTwoPrimes` to check the proof. [Affine-plane construction](../../Unsolved/Papers/HadamardSquareSeed.lean) · [Tensor and modulus scaling](../../Unsolved/Papers/HadamardTensorScale.lean)

## Seeds in every arithmetic progression

For each fixed odd $m$, each period $D>0$, and each residue $r$, there are arbitrarily large $k\equiv r\pmod D$ for which order $4k$ admits a $4m$-modular matrix. In particular, suppose a single positive increment $t$, divisible by $m$, takes any valid quarter-order in one class modulo $m$ to another valid quarter-order. Choose a seed in each of the finitely many compatible classes modulo $t$. Above the largest seed, repeated increments give every quarter-order in the original class. [Both theorems in Lean](../../Unsolved/Papers/HadamardProgressionSeeds.lean)

Write $g=\gcd(r,D)$, $d=D/g$, and $a=r/g$, a unit modulo $d$. The Paley prime-selection argument gives $c>0$ and a unit $x$ modulo $d$ such that there is an ordinary Hadamard matrix of order $4gc$ and $c\equiv ax^2\pmod d$. In the prime selection, the residue prescribed for the quarter-order already contains $g$. In the even quarter-order case with prime $2gc-1\equiv3\pmod4$, doubling the type-I matrix gives the required order. Choose an arbitrarily large prime $t>m$ with $t\equiv x^{-1}\pmod d$. Tensor the ordinary matrix with the affine-plane $m$-modular matrix of order $t^2$ and reduce the modulus from $4gcm$ to $4m$. Its quarter-order $gct^2$ is congruent to $r$ modulo $D$ and can exceed any bound. Run `lake build Unsolved.Papers.HadamardProgressionSeeds` to reproduce the proof. [Paley prime orders](../../Unsolved/Papers/HadamardPaleyPrimeSeed.lean) · [Prescribing the common factor](../../Unsolved/Papers/HadamardPaleyUnitSeed.lean) · [Classical Paley constructions](https://doi.org/10.1002/sapm1933121311)

## Orders coprime to odd prime powers

Fix an odd prime $p$ and a positive exponent $e$. For sufficiently large $n$ coprime to $p$, an $n$ by $n$ sign matrix orthogonal modulo $p^e$ exists exactly when $n$ is even or $n$ is a square modulo $p$. The order threshold may depend on $p^e$. The determinant gives necessity at odd orders. A unit square modulo $p$ lifts to a unit square modulo $p^e$, where the earlier construction supplies matrices of either parity. The remaining orders have nonsquare reduction. Multiples of four are already covered. [Coprime spectrum in Lean](../../Unsolved/Papers/HadamardPrimePowerSpectrum.lean) · [Unit-square theorem](../../Unsolved/Papers/HadamardOddCompositeSquares.lean) · [Prime-modulus conjecture](https://arxiv.org/abs/1409.0148)

For $n\equiv2\pmod4$ we need a matrix at some order $L\equiv2\pmod4$ whose residue modulo $p$ is nonsquare. If $p\equiv3,5\pmod8$, take the ordinary order-two matrix. If $p\equiv7\pmod8$, the projective-plane extension gives order $-4\bmod p^e$: choose its field size $t\equiv-1\pmod{p^e}$ and the Paley seed prime $q\equiv-5\pmod{p^e}$, with $t\equiv1$ and $q\equiv3\pmod4$. For $p\equiv1\pmod8$, take the earlier primitive unit $c$ modulo $p$ and an even $d$ satisfying $c^d(2-c)=1$, with $2-c$ a nonzero square. Lift $c$ to an arbitrary unit $y$ modulo $p^e$. Set $D=dp^{e-1}$, $a=y^D$ and $x=2-a^{-1}$. Reduction gives $x=c\pmod p$. The reduction map on units has kernel of order $p^{e-1}$, so $x^D=y^D=a$ and $x^D(2-x)=1$ modulo $p^e$. This lifts the parameter relation while preserving the even dimension. [Parameter lift](../../Unsolved/Papers/HadamardPrimePowerLift.lean) · [Nonsquare construction](../../Unsolved/Papers/HadamardPrimePowerNonsquare.lean)

Choose $t,q\equiv1\pmod4$ prime with $t\equiv x$ and $q\equiv a^{-1}x^{-1}\pmod{p^e}$. The points of the projective geometry have number $v=1+t+\cdots+t^D\equiv2a$, and $q(v-1)\equiv1$. The projective incidence and conference blocks therefore give an order $L=(q+1)v$ congruent to two modulo four. Its reduction modulo $p$ is $4/(c(2-c))$, a nonsquare. For any requested nonsquare unit order $n\equiv2\pmod4$, the ratio $n/L$ is a square modulo $p$. Lift its square root modulo $p^e$ and choose an odd prime $s>p^e$ in that class. Tensoring the order-$L$ matrix with the affine-plane matrix at $s^2$ puts the seed in the class $n\bmod4p^e$. Its predecessor is a unit because $n\not\equiv1\pmod p$. Propagation and a maximum over finitely many residue classes finish the proof. [Affine-plane construction](../../Unsolved/Papers/HadamardSquareSeed.lean) · [Propagation](../../Unsolved/Papers/HadamardOddUnitPropagation.lean)

## All large orders at prime squares with prime three modulo four

For $p\equiv3\pmod4$ the large orders admitting a matrix modulo $p^2$ are precisely the following: multiples of $p^2$, multiples of four, and orders coprime to $p$ which are even or square modulo $p$. To see the remaining obstruction, suppose $p$ divides the order exactly once. The row code modulo $p$ is self-dual. Its discriminant forces $4\mid n$ since $-1$ is a nonsquare at $p$. Conversely, multiples of $p^2$ admit the all-ones matrix and sufficiently large multiples of four have the earlier construction. For example, modulo 49 this distinguishes sufficiently large orders divisible by seven exactly once according to divisibility by four. The bound is existential. Run `lake build Unsolved.Papers.HadamardPrimePowerSpectrum` to reproduce both theorems. [Self-dual row code](../../Unsolved/Papers/HadamardPrimeSquareObstruction.lean) · [Classification](../../Unsolved/Papers/HadamardPrimePowerSpectrum.lean)

## All odd orders at every odd prime power

For every fixed odd prime power $m=p^e$, there is a threshold above which an odd order $n$ admits an $m$-modular Hadamard matrix exactly when $n$ is a square modulo $m$. Here zero counts as a square, as do nonzero squares divisible by $p$. For instance, modulo 125 the order can be divisible by 25 exactly: the unit remaining after division must be a square modulo five. The proof below handles these partially divisible orders without assuming an ordinary Hadamard conjecture or an asymptotic existence theorem for Latin squares. [Prime-power equivalence](../../Unsolved/Papers/HadamardSingularSpectrum.lean)

**Necessity.** In fact every odd order admitting a matrix at any odd modulus $m$ must be square modulo $m$. Work at one prime power. Write $n=p^s c$ with $p\nmid c$. If $s\ge e$ the residue is zero. Otherwise divide the entire integral Gram matrix by $p^s$ to obtain $B$, with $B\equiv cI\pmod p$. Its determinant is a unit modulo $p$ and
$$(\det H)^2=p^{sn}\det B.$$
The $p$-adic valuation forces $s$ even, and cancellation shows $\det B$ is an integer square. Thus $c^n$ is square modulo $p$. As $n$ is odd, $c$ is square there and has a square root modulo $p^e$. Multiplication by $p^{s/2}$ gives a root of $n$. The Chinese remainder theorem combines the roots at different prime powers. The argument applies directly to the integer Gram congruence even when dividing its determinant congruence by $n^{n-1}$ would discard information. [Determinant and Chinese remainder proof](../../Unsolved/Papers/HadamardSingularDet.lean) · [Earlier coprime criterion](https://arxiv.org/abs/1307.1981)

**A seed for every square class.** Fix any odd $m$. For any integer $x\ge0$, we construct an odd $t\equiv x\pmod m$ with a matrix at order $t^2$. It suffices to do this for primes and for zero and one, since tensor products multiply orders. For an odd prime $a$, choose a larger prime $b\equiv2\pmod m$. Pair the $a$ finite slopes of the affine plane over $\mathbf F_a$ with $a$ distinct slopes over $\mathbf F_b$. On the product there are $r=a$ parallel classes, each line has $Q=ab$ points, and every pair of lines from distinct classes meets in one point. Let $D_{xy}$ count selected classes in which $x,y$ lie on the same line. Thus $D_{xx}=r$, each off-diagonal entry is zero or one, each row sum is $rQ$, and $D^2=QD+r(r-1)J$. Since $Q\equiv 2r\pmod m$, the matrix $J-2D+QI$ has sign entries modulo $m$ and square $Q^2I$. This is the Latin square graph construction applied with prescribed modular parameters. [Classical graph parameters, §8.4](https://homepages.cwi.nl/~aeb/math/srg/rk3/srgw.pdf) · [Product construction in Lean](../../Unsolved/Papers/HadamardProductNet.lean)

An affine-plane square seed for an odd prime congruent to $2^{-1}\pmod m$ removes the extra factor of two in the root $ab$. The root class two itself comes directly from an affine plane of a larger odd prime size. Zero uses the all-ones matrix at order $m^2$, and one the one-entry matrix. Having constructed a matrix of odd square order in the desired residue, tensor it with a matrix of order one modulo $m$ in the required class modulo four. Such an order exists by the unit-square tail and the Chinese remainder theorem. This supplies a seed modulo $4m$ for every square target. For $m=p^e$, if $p\mid n$ the predecessor is a unit and the seed propagates. If $p\nmid n$, the unit-square theorem applies directly. At any odd modulus the same argument works whenever the order or its predecessor is a unit. [All square seeds](../../Unsolved/Papers/HadamardSingularSquareSeed.lean) · [Odd-order classification](../../Unsolved/Papers/HadamardSingularSpectrum.lean)

At even orders of even $p$-adic valuation the same method also proves eventual existence. In the nonsquare unit-part case, multiply an odd square-order seed by the even nonsquare seed before propagating. For example, the result applies to every sufficiently large even $n$ exactly divisible by $p^2$, regardless of the residue of $n/p^2$ at $p$. Run `lake build Unsolved.Papers.HadamardSingularSpectrum` for the two parity results. [Even-valuation theorem](../../Unsolved/Papers/HadamardSingularSpectrum.lean)

## Two quadratic characters give the required block

For a prime $p\equiv3\pmod4$ let $C_p(i,j)=\chi_p(j-i)$, with $\chi_p(0)=0$.
The rows sum to zero, distinct rows have integer inner product $-1$, and
$C_p$ is skew-symmetric. Consequently $B_q=C_q+I_q$ is a sign matrix
with row sums $1$ and distinct row products $-1$. In the product index
set $\mathbb F_p\times\mathbb F_q$ use the sign matrix

$$
 S=C_p\otimes J_q+I_p\otimes B_q .
$$

Its rows sum to one. Rows in the same outer block have distinct-row
inner product $q(p-1)-1$. For rows in different outer blocks the
constant blocks contribute $-q$. The two mixed terms sum to zero
by skew-symmetry of $C_p$ and the row sums of $B_q$. Thus if
$pq\equiv1\pmod\ell$, every distinct-row product is $-q$, so $S$ extends
any solution of order $n\equiv1+q\pmod\ell$ by $pq-1$.
[Character correlation in Lean](../../Unsolved/Papers/HadamardModSevenPaley.lean) ·
[Product construction in Lean](../../Unsolved/Papers/HadamardCharacterBlock.lean)
