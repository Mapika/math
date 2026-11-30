# Eventual modular Hadamard existence for every odd part

For each odd positive integer $m$ there is a threshold $N(m)$ such that,
for every $n\ge N(m)$, a sign matrix of order $n$ with
$HH^{\mathsf T}\equiv nI\pmod{4m}$ exists exactly when $4\mid n$.
The threshold may depend on $m$. In particular this establishes the
asymptotic assertion for each fixed odd modulus and for twice each
fixed odd modulus at orders divisible by four, by reduction from $4m$.
The ordinary Hadamard conjecture and the determination of the finite
exceptional sets are separate questions.
[Integer theorem](../../Unsolved/Papers/HadamardOddPartAsymptotic.lean)

## Expanding a specified Hadamard submatrix

Work modulo $M$. Suppose $H$ is an order-$n$ modular Hadamard matrix
with a specified $s$-by-$s$ submatrix $C$ satisfying
$CC^{\mathsf T}=sI$ over the integers. Row and column indices may be
permuted independently. Write
$$H=\begin{pmatrix}A&X\\Y&C\end{pmatrix}.$$
Let $B$ be a sign matrix of positive order $v$. Assume that
$v\equiv1$, every row sum is 1, and the product of distinct rows is
$b$, all modulo $M$. Replace $H$ by
$$
\begin{pmatrix}
 A & X\otimes{\bf1}_v^{\mathsf T}\\
 Y\otimes{\bf1}_v & C\otimes B
\end{pmatrix}.
$$
If $s(1-b)\equiv n\pmod M$, this gives a modular Hadamard matrix of
order $n+s(v-1)$ containing $C$ again.
[Expansion and preservation of the submatrix](../../Unsolved/Papers/HadamardMinorExtension.lean)

For two rows from the first group the copied columns contribute $v$
times their former contribution. A first-group row and a second-group
row have their old inner product because each row of $B$ sums to 1.
For lower rows labelled $(i,x)$ and $(j,y)$, the contribution from the
enlarged corner is $(CC^{\mathsf T})_{ij}(BB^{\mathsf T})_{xy}$.
If $i\ne j$, this and the old corner contribution both vanish.
If $i=j$ and $x\ne y$, the product becomes $n-s+sb=0$.
All entries are signs. There is an entry of $B$ equal to $1$ in the
coefficient ring: if every entry of one row were $-1$, its row sum
would give $1=-v=-1$ and that row would itself consist of ones in
the ring. Fixing the row and column of such an entry retains a literal
copy of $C$ in $C\otimes B$.

The two-prime character block used here has $v=PQ$, row sum 1 and
off-diagonal product $-Q$ when $P,Q$ are primes congruent to 3 modulo
four and $PQ\equiv1\pmod M$. Thus the order condition becomes
$n\equiv s(1+Q)\pmod M$. The classical quadratic-character identities
for the two Paley tables and the resulting signed block are checked
separately. [Character block](../../Unsolved/Papers/HadamardCharacterBlock.lean)

## Choosing the order of the submatrix

Fix a quarter-order residue $k=r\pmod m$. Choose an ordinary Hadamard
order $s=4a$ for which both $a$ and $r-a$ are units modulo $m$.
For a local construction select $e\in\{2,4\}$ and a residue $a_0$
such that, at each prime dividing $m$, the three quantities
$a_0$, $r-a_0$, $ea_0-1$ are nonzero. At an odd prime $p\ge5$ this
excludes at most three residues. At $p=3$, choose $e$ so that $e^{-1}$
and the nonzero forbidden residue $r$, if any, coincide. The Chinese
remainder theorem combines these choices. Dirichlet's theorem gives a
prime $ea-1$ with $a$ in the desired class and with $a$ odd: for $e=4$
use Paley type I, and for $e=2$ use Paley type II. In particular an
ordinary matrix $C$ of order $4a$ exists.
[Paley parameter choice](../../Unsolved/Papers/HadamardPaleyMinorOrder.lean)

Take $Q=(r-a)/a\pmod m$ and $P=Q^{-1}\pmod m$ as prime
representatives both congruent to 3 modulo four; these additional
congruences are compatible since $m$ is odd. Now $PQ=1\pmod{4m}$
and $4a(1+Q)=4r\pmod{4m}$, so the expansion increases the quarter-order
by $D=a(PQ-1)>0$, a multiple of $m$. It works repeatedly at every
marked order in the class. [Prime pair and congruences](../../Unsolved/Papers/HadamardOddPartParameters.lean)

## Starting matrices in every required progression

For any positive integer $D$ and any prescribed residue of the
quarter-order, the progression-seed theorem first gives arbitrarily
large order-$4k$ matrices $A$ modulo $4m$ in that progression.
Normalize $A$ to have a specified entry equal to 1. Pick a prime
$t>D+s+2$ with $t=4\pmod m$ and an $L>s$ divisible by $\varphi(D)$.
Then $t^L=1\pmod D$. For $E=J_t-2I_t$ the product of two distinct
rows is $t-4$, divisible by $m$. Products of row inner products
show that $A\otimes E^{\otimes L}$ works modulo $4m$: differing
first indices supply a multiple of $4m$ from $A$; equal first
indices supply the factor $4k$ multiplying a multiple of $m$.
Its quarter-order is still $k\pmod D$.
[Unmarked progression theorem](../../Unsolved/Papers/HadamardProgressionSeeds.lean) · [Marked progression theorem](../../Unsolved/Papers/HadamardMarkedSeeds.lean)

The tensor power contains any specified $s$-by-$s$ sign matrix.
Index it by words on the $t$ letters $0,1,\ldots,t-1$; an entry has
one minus sign per coordinate on which the two words agree. Row $i$
uses letter 0 in coordinate $i$ and 1 elsewhere. In the first $s$
positions, column $j$ uses 0 exactly at the negative entries of
column $j$ of $C$, and otherwise uses its private letter $j+2$ (with
indices starting at zero). In every later position it uses $j+2$.
Consequently the row and column embeddings are injective even for a
matrix with repeated columns. The tensor block at the specified
entry of $A$ therefore contains $C$. The sign encoding is the Walsh
embedding of Banica–Nechita–Schlenker with an alphabet chosen to
preserve the quarter-order progression.
[Banica–Nechita–Schlenker, Proposition 2.2](https://arxiv.org/pdf/1311.0764#page=5)

Choose one marked seed in each residue modulo $D$ lying over $r$.
Every larger quarter-order in its finer class is reached by iterating
the expansion. Taking a maximum over these finitely many seeds and
then over $r\bmod m$ gives one threshold. Conversely, three distinct
normalized rows of a sign matrix orthogonal modulo four imply
$4\mid n$ by counting the four column patterns of the last two rows.
[Complete formal assembly](../../Unsolved/Papers/HadamardOddPartAsymptotic.lean)

## Prior-art comparison, 26 November 2026

Marrero–Butson give the underlying modular design and tensor
constructions. Kuperberg uses a normalized core to add a symmetric
design, with asymptotic prime-modulus theorems and additional
arithmetic hypotheses for the general prime construction.
The survey of Egan–Kotsireas–London–Ó Catháin and Eliahou's recent
paper describe the full-order modular existence question and known
special moduli. The result here allows a different ordinary submatrix
in each quarter-order class and keeps it in each enlarged matrix.
[Marrero–Butson](https://doi.org/10.4153/CJM-1972-114-7) ·
[Kuperberg](https://arxiv.org/abs/1409.0148) ·
[Eliahou](https://doi.org/10.1007/s10801-026-01544-5) ·
[2026 survey, §5.4](https://arxiv.org/html/2610.27175v2#S5.SS4)

We also checked submatrix extension and expansion, bordered products,
Scarpis multiplication, submatrix embeddings, and closed-quadruple
switching. Scarpis's construction and Đoković's generalization give
ordinary matrices of order $q(q+1)$ from order $q+1$. Orrick's
closed-quadruple switching produces new matrices of the same order.
Wallis, Craigen, and the Walsh construction cited above provide
ordinary embeddings; Frankl–Rödl–Wilson give an embedding into every
sufficiently large ordinary Hadamard matrix. Those results predate the
present modular progression argument. We found no source for the
stated combination of a retained submatrix, an additive order
increment, and coverage of every large multiple of four at all fixed
moduli of the form $4m$ with $m$ odd. This comparison does not
establish priority over every earlier construction.
[Scarpis–Đoković](https://arxiv.org/abs/1601.00635) ·
[Orrick](https://arxiv.org/abs/math/0507515) ·
[Wallis](https://doi.org/10.1080/03081088608817732) ·
[Craigen](https://doi.org/10.1080/03081089108818059) ·
[Frankl–Rödl–Wilson, Theorem 1.4](https://www.renyi.hu/~pfrankl/j55.pdf)

For a shorter proof in a restricted family, take $m$ to be the product
of three distinct primes each congruent to $1$ or $7$ modulo eight.
If $k$, $2k-1$ and $4k-1$ all share a divisor with $m$, their prime
supports are disjoint. At the three primes the class of $k$ is
therefore $0,1/2,1/4$ in some order. Each is a square because 2 is a
square at these primes. Moreover $k-1$ is a unit at all three, since
none is 3. The existing square-class theorem modulo $m$ gives a matrix
of order $k$ in the tail, and tensoring with the ordinary order-four
matrix gives the result. [Independent three-prime proof](../../Unsolved/Papers/HadamardThreeSplitPrimes.lean)

## Orders divisible by sixteen at every positive modulus

For **every fixed positive integer $M$**, all sufficiently large orders
$n$ divisible by sixteen admit an integer sign matrix with
$HH^{\mathsf T}\equiv nI\pmod M$. This allows $M$ to have an arbitrarily
large power of two as a factor while keeping the same divisibility
condition on $n$. The threshold depends on $M$. This statement gives
existence on one progression; other progressions may also occur.
[Integer formulation](../../Unsolved/Papers/HadamardSixteenAsymptotic.lean)

Fix $r\pmod M$ and write $M=2^e m$ with $m$ odd. Choose an odd $a>0$
with an ordinary matrix of order $4a$ such that $a$ and $4r-a$ are
units modulo $m$, using the Paley choice above with residue $4r$.
Both are odd and therefore units modulo $4M$. Choose primes
$$Q\equiv(4r-a)a^{-1},\qquad P\equiv Q^{-1}\pmod{4M}.$$
The residue for $Q$ is $-1$ modulo four, so both primes are congruent
to three modulo four. We have
$$PQ\equiv1\pmod{4M},\qquad 4r\equiv a(1+Q)\pmod{4M}.$$
For every $k\equiv r\pmod M$, the order $16k$ satisfies the expansion
condition $16k\equiv4a(1+Q)\pmod M$. Its increment in the
sixteenth-order $k$ is $D=a(PQ-1)/4$, a positive multiple of $M$.
[Kernel-checked parameters](../../Unsolved/Papers/HadamardSixteenParameters.lean)

There are arbitrarily large **ordinary** Hadamard matrices of order
$16k$ in every prescribed progression $k\equiv u\pmod D$.
Indeed, apply the preceding parameter choice with $M=D,r=u$ to
obtain an ordinary order $4a$ and a residue $Q$ with
$4u\equiv a(1+Q)\pmod{4D}$. Choose an arbitrarily large prime
$T\equiv Q\pmod{4D}$. Paley type I at $T$ gives an ordinary
matrix of order $4b=T+1$. The product matrix has order $16ab$ and
$a b\equiv u\pmod D$. This establishes unbounded existence in each
progression, sufficient to choose starters above any fixed threshold.
[Two ordinary factors and marked seeds](../../Unsolved/Papers/HadamardSixteenSeeds.lean)

Frankl, Rödl and Wilson's Theorem 1.4 implies that such a starter,
taken sufficiently large, contains the prescribed sign matrix $C$.
Their theorem gives the asymptotic count of patterns. The formal
proof separately derives the existence consequence. For a set of
columns $S$, column orthogonality gives the identity
$$\sum_i\left(\sum_{j\in S} H_{ij}\right)^2=n|S|.$$
Hence fewer than or equal to $4n/|S|$ rows have absolute sum greater
than $|S|/2$. Select rows one at a time, simultaneously keeping at
least a quarter of every remaining set of candidate columns for each
specified column of $C$. The displayed bound and the number of
candidate sets leave a fresh row at every step when
$n\ge(s+1)4^{s+1}+s+1$, for $s$ the size of $C$. The surviving
candidate sets are large enough to choose distinct columns. Finally,
iterate the expansion from one marked starter in every finer class
modulo $D$ and take the maximum of the finitely many bounds.
[Frankl–Rödl–Wilson, Theorem 1.4](https://www.renyi.hu/~pfrankl/j55.pdf#page=2) ·
[Formal embedding theorem](../../Unsolved/Papers/HadamardFixedPattern.lean) ·
[Finite-progression assembly](../../Unsolved/Papers/HadamardSixteenAsymptotic.lean)

There is a two-adic limit to this choice of marked submatrix. If
$4\mid M$, then $v=1\pmod4$ and each row of $B$ has sum $1\pmod4$,
so every row has an even number of negative entries. Distinct rows
are at even Hamming distance, giving $b=1\pmod4$ whenever $v>1$.
Consequently, when $16\mid M$ and $4\mid s$, the expansion can only
start at an order divisible by sixteen. This explains why the theorem
at arbitrary $M$ does not determine the other multiples of four.

## Odd orders at any odd modulus

For each fixed odd positive integer $m$, every sufficiently large order
whose residue modulo $m$ is a square admits an $m$-modular Hadamard matrix.
At odd orders the converse holds even below the threshold. For instance,
every sufficiently large odd order congruent to 36 modulo 45 works.
In this class the order shares the factor nine with 45 and its predecessor
shares the factor five with 45. The earlier unit and unit-predecessor
arguments each miss this example.
[Integer equivalence](../../Unsolved/Papers/HadamardCompositeOddSpectrum.lean) ·
[Odd-order obstruction](../../Unsolved/Papers/HadamardSingularDet.lean)

Fix a desired order class $r$ modulo $m$. Since four is invertible,
apply the Paley minor choice to $r/4$ and obtain an ordinary minor of
order $s=4a$ with $a$ a unit modulo $m$. Choose a prime $Q$ congruent
to three modulo four with $s(1+Q)\equiv r\pmod m$. Write $c=4m$.
Choose a second prime $P$ so large that
$PQ=1+c(1+cb)$ for some nonnegative $b$. Dirichlet's theorem applies
because $Q$ and $1+c$ are units modulo $c^2$. This choice also gives
$P\equiv3\pmod4$. The increase in matrix order is now
$s(PQ-1)=mL$, where $L=4s(1+cb)$ is coprime to $m$.
[Increment and coprimality](../../Unsolved/Papers/HadamardPrimitiveIncrement.lean)

For a square residue $r=x^2$ we need a matrix in each finer
progression $n\pmod{mL}$ with $n\equiv r\pmod m$. Let $b'$ be
the odd part of $L$. Choose a root congruent to $x$ modulo $m$ and
to one modulo $b'$. The square-order construction at the enlarged
odd modulus $mb'$ gives an odd $t$ in this root class and a matrix
at order $t^2$. Thus $t^2$ is invertible modulo $L$. Reduce the
matrix to modulus $m$ and tensor it with a matrix of sufficiently
large order $h$ chosen by the Chinese remainder theorem so that
$h\equiv1\pmod m$ and $h\equiv n/t^2\pmod L$. The unit-square
theorem at modulus $m$ guarantees the second matrix exists.
Its tensor product has the prescribed order class modulo $mL$.
[Progression seeds](../../Unsolved/Papers/HadamardSquareProgressionSeed.lean)

Mark the chosen submatrix in each starting matrix by the sign-word
construction, preserving its order class modulo $mL$. Each application
of the marked extension now adds exactly $mL$. There are finitely many
starting progressions and finitely many square residues. Taking the
maximum of their thresholds proves sufficiency. The converse follows
from the integral Gram determinant at each prime power dividing $m$
and the Chinese remainder theorem. Lee and Szöllősi's coprime
determinant condition and Kuperberg's prime-modulus conjecture are
the closest comparisons identified in our search.
[Marked seeds](../../Unsolved/Papers/HadamardMarkedSeeds.lean) ·
[Lee–Szöllősi](https://arxiv.org/abs/1307.1981) ·
[Kuperberg](https://arxiv.org/abs/1409.0148)

## Eventual periodicity of the whole order spectrum at odd moduli

For every odd $m$, there is one threshold beyond which a matrix exists
at order $n$ exactly when **some** order in its class modulo $4m$ admits
a matrix. Thus $4m$ is a period of the eventual spectrum. For a class
two modulo four, producing a single matrix now settles eventual existence
in that entire class. This result leaves open which of those classes are
occupied at many composite moduli. For example, at modulus nine the known
prime-power obstruction excludes every order $6\pmod{36}$, while the
class $24\pmod{36}$ consists of multiples of four and is eventually full.
[Occupancy and periodicity](../../Unsolved/Papers/HadamardOrderPeriod.lean) ·
[Prime-power obstruction](../../Unsolved/Papers/HadamardPrimePowerFull.lean)

Suppose a matrix exists at order $2t$ with $t$ odd. Set $A=mt$. Choose
an odd Paley quarter-order $a$ invertible modulo $A$, with
$4a(1+Q)\equiv2t\pmod m$ for a prime $Q$ three modulo four and coprime
to $A$. We can arrange that the marked increase is $16mK$, with $K$
odd and coprime to $A$. To see the extra freedom, put $c=4m$. At each
odd prime dividing $A$ choose $b\equiv1$ unless $c\equiv-1$, in which
case choose $b\equiv-1$. Both $b$ and $1+cb$ are then units at the
prime. Choose $b$ odd in these classes. Dirichlet gives a prime $P$ with
$PQ\equiv1+cb\pmod{4Ac}$. Consequently $PQ-1=c(b+4Az)$ for some
nonnegative $z$, and $K=a(b+4Az)$ has the desired coprimality.
[Prime and minor selection](../../Unsolved/Papers/HadamardAvoidingIncrement.lean)

For each finer class $u\pmod{16mK}$ with $u\equiv2t\pmod{4m}$, select
a sufficiently large $h\equiv1\pmod m$ with $th\equiv u/2\pmod{8K}$.
This uses the coprimality of $m$ and $t$ separately to $8K$. Tensor the
given matrix with the available matrix of order $h$, mark the resulting
matrix while preserving its class, and iterate the increment. This treats
every twice-odd class possessing any witness. The odd-order square test
and the four-divisible construction treat the other classes. The maximum
over the finitely many occupied classes gives the common threshold.
[Tensor seeds](../../Unsolved/Papers/HadamardTwiceOddSeeds.lean) ·
[Class iteration](../../Unsolved/Papers/HadamardCompositeOddSpectrum.lean)
