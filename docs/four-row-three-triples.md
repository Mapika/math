# Four rows with three distinct triple supports

Mark Marosi and GPT · A human–AI collaboration

Number the rows $0,1,2,3$. For each $i=1,2,3$ there is one column
$C_i$ observed in all rows except $i$. Allow any additional columns
observed in exactly two rows, and any empty or singleton columns.
There is no full column. Row 0 is the common row of the three triples.
Call rows 1,2,3 the leaves.

**Theorem.** Every strictly positive assignment admitting
a signed rank-at-most-two completion also admits a nonnegative one if
and only if **all pair supports contain a common leaf**. The empty
set of pair supports satisfies the condition. On these masks every
strictly positive assignment has a strictly positive completion of
rank at most two, with no signed-feasibility hypothesis. On every
other mask there are strictly positive data in $\{1,2,3\}$ admitting
a signed rank-two completion and no nonnegative rank-at-most-two
completion. With each pair multiplicity clipped at two, 73 of 729
labeled masks for this center are good.

## Pairs having a common leaf

Let $i$ belong to every pair and denote the other two leaves by $j,k$.
For now ignore singleton and empty columns. Normalize all columns by
their entry in row $i$. That entry is observed and positive in every
column except $C_i$. Assign it a value $L>0$ in $C_i$ and let
$L\to\infty$ for the purpose of choosing one finite construction.
We build every normalized column from a parameter $t$ using the
constant 1 in row $i$, $t$ in row 0, and affine functions $f_j(t)$
and $f_k(t)$ in the two other rows.

For the three core columns use their known normalized row-0 values
as parameters. In $C_i$ this gives $t=\delta=C_i(0)/L\to0$.
In $C_j$ and $C_k$ these parameters are fixed strictly positive
numbers. Define $f_j$ by its known values in $C_i$ and $C_k$,
and $f_k$ by its known values in $C_i$ and $C_j$. The two interpolation
points for each function are distinct for large $L$. In both cases
the normalized value at $\delta$ is positive and tends to zero,
while the other known value is fixed positive. Each affine function
therefore converges coefficientwise to a strictly positive multiple
of $t$.

Every extra pair specifies one row besides $i$. If this is row 0,
take its prescribed normalized value for $t$. Otherwise solve its
affine equation for $t$. The slopes tend to positive constants, so
each such parameter tends to a finite strictly positive number.
Consequently all four entries are positive for large finite $L$ on
all columns other than $C_i$. In $C_i$ the four normalized entries
are positive by construction. Finiteness allows one common $L$.
The columns are affine in one parameter and hence span a space of
dimension at most two. Undoing the positive column scaling preserves
rank and positivity. Singleton columns can use a positive multiple
of any completed column, and an empty column can copy one.

## Three minimal obstructions

A pair $0i$ is a spoke. If there are two different spokes, use the
first obstruction below, permuting the leaves. If just one spoke type
$0i$ occurs and the common-leaf condition fails, there is a pair on
the other two leaves. This is the second obstruction. With no spokes,
failure of the common-leaf condition means all three leaf pairs occur,
giving the third obstruction.

It suffices to give data for the indicated columns. Every additional
pair is contained in the support of at least one core column. Copy the
full signed value vector of that core column into the new column and
observe the two indicated positions, which are strictly positive.
The same operation handles singletons and empty columns. Thus every
displayed obstruction extends to all larger pair collections without
raising the signed rank or introducing any new observed value.
A dash in the tables marks a missing observation.

### Two different spokes

| Row | $C_1$ | $C_2$ | $C_3$ | pair 01 | pair 02 |
| --- | --- | --- | --- | --- | --- |
| 0 | 1 | 1 | 1 | 3 | 1 |
| 1 | – | 2 | 1 | 1 | – |
| 2 | 1 | – | 1 | – | 2 |
| 3 | 1 | 3 | – | – | – |

Rows 0 and 2 are independent on $C_1$ and the last column. Agreement
on these rows gives $C_1=C_3$ in any rank-at-most-two completion.
Now $C_1,C_2$ are independent on rows 0 and 1. On these two columns
row 3 equals twice row 1 minus row 0, so the same identity holds
everywhere. The pair 01 forces $-1$ in row 3. A signed witness uses
$F(t)=(1,t,t,2t-1)^T$ and columns $F(1),F(2),F(1),3F(1/3),F(2)$.

### A spoke and its disjoint leaf pair

| Row | $C_1$ | $C_2$ | $C_3$ | pair 03 | pair 12 |
| --- | --- | --- | --- | --- | --- |
| 0 | 1 | 1 | 1 | 1 | – |
| 1 | – | 1 | 3 | – | 3 |
| 2 | 2 | – | 3 | – | 1 |
| 3 | 1 | 1 | – | 3 | – |

Rows 0 and 3 are independent on $C_1$ and the spoke, hence $C_1=C_2$.
The independent columns $C_1,C_3$ force twice row 2 to equal row 1
plus three times row 0. The pair 12 requires $-1/3$ in row 0.
With $F(t)=(1,t,(t+3)/2,t)^T$ the columns
$F(1),F(1),F(3),F(3),-F(-9)/3$ form a signed witness.

### All three leaf pairs

| Row | $C_1$ | $C_2$ | $C_3$ | pair 12 | pair 13 | pair 23 |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 1 | 1 | 1 | – | – | – |
| 1 | – | 3 | 2 | 3 | 1 | – |
| 2 | 2 | – | 3 | 1 | – | 1 |
| 3 | 1 | 3 | – | – | 3 | 3 |

In any signed rank-two fit the three core columns are pairwise distinct:
each pair has row 0 equal and differs at its other common observed row.
Write $C(t)=C_1+t(C_2-C_1)$. Since row 0 equals 1 in all three core
columns, $C_3=C(z)$ for some $z\notin\{0,1\}$. Interpolation gives
$$
 C(t)=\big(1,(3z-2-t)/(z-1),\ 2+t/z,\ 1+2t\big)^T.
$$
Every additional column is $hC_1+k(C_2-C_1)$, including columns
with $h=0$. Its entries follow from its two observed values. For the
pair $ij$, denote the forced value in row $a$ by $X_{a,ij}$. Multiplying
out the two linear equations in $h,k$ yields the following identities.
They hold even at a zero of a displayed denominator when written
in the multiplied form shown.
$$
\begin{aligned}
3(2z-1)X_{0,13}&=2z+1,\\
3z(2z-1)X_{2,13}&=4z^2+10z-5,\\
(4z-1)X_{0,23}&=2z-3,\\
(z-1)(4z-1)X_{1,23}&=6(z^2-3z+1),\\
(5z-2)X_{3,12}&=-3(2z^2-4z+1).
\end{aligned}
$$

For $z<0$, nonnegativity of row 3 of $C(z)$ and row 2 of $C(1)$
requires $1+2z\ge0$ and $2+1/z\ge0$, hence $z=-1/2$.
But $X_{2,13}=-3$ there. For $0<z\le1/2$, the first identity is
incompatible with $X_{0,13}\ge0$. For $1/2<z<1$ the third identity
forces $X_{0,23}<0$. For $1<z\le2$, $z^2-3z+1\le-1$ and the
fourth identity forces $X_{1,23}<0$. For $z\ge2$ the last identity
forces $X_{3,12}<0$. This exhausts the admissible real parameters.

For a signed witness choose $z=2$, use $C(0),C(1),C(2)$ and solve
the two observation equations in each pair column. Their determinants
in the basis $C(0),C(1)-C(0)$ are $(5z-2)/(z(z-1))$,
$3(2z-1)/(z-1)$ and $(4z-1)/z$ respectively, all nonzero at 2.

Each of the three stars about a leaf allows 27 pair-multiplicity
vectors in $\{0,1,2\}^6$. Two such stars intersect in the three
choices for their connecting pair. All three intersect in the empty
vector. Inclusion-exclusion gives $3\cdot27-3\cdot3+1=73$.

## Prior work

The 27 November 2026 check covered equivalent positive partial matrix
masks, projected cones and typical ranks on four-row patterns, the
published Question 2 and the project's three-row and anchored-pair
criteria. Kubjas and Metsälampi characterize three-by-three masks and
give a general geometric criterion. Bernstein, Blekherman and Sinn analyze
the signed four-by-four missing-diagonal mask. The earlier four-row note
settles some families and gives a finite obstruction bound. Historical
priority for this distinct three-triple classification remains unverified.
[Kubjas and Metsälampi](https://doi.org/10.1016/j.laa.2026.04.032) ·
[Bernstein, Blekherman and Sinn, Example 3.1](https://arxiv.org/pdf/1802.09513#page=9) ·
[Earlier four-row criteria](four-row-completion.md)

## Reproducible check

For each of the three witness tables the checker asks a real arithmetic
solver to set every three-by-three minor to zero. It verifies feasibility
with signed missing entries and infeasibility with nonnegative missing
entries. Over all 729 clipped pair multiplicity vectors it compares the
three obstruction tests with the common-leaf criterion. For every one
of the 73 good masks it runs the construction twice in rational
arithmetic, using the all-ones data and a positive rational assignment,
and checks every observation and the positivity of the completed matrix.
[Exact replay](../examples/four_row_three_triples.py)

An independent internal reviewer rederived the five identities for the
leaf triangle directly from the observation equations. The strongest
objection was that a pair column could have a zero in its missing center
entry, making an affine normalization invalid. The proof writes such
columns in the full linear span with unrestricted coefficient $h$ and
uses the equations in multiplied form, so zero center entries and
singular interpolation pivots are included. The reviewer also checked
the parameter intervals, explicit signed witnesses, all pair extensions
and the common-leaf construction when two positive core parameters
coincide. No unresolved objection was identified in the internal review.
