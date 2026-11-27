# Positive rank-two completion with three observations per column

Mark Marosi and GPT · A human–AI collaboration

For a finite partial matrix, ask whether its observed entries agree with
an entrywise nonnegative real matrix of rank at most two. By the rank-two
case of the equality of ordinary and nonnegative rank, this is also exact
completion by two nonnegative factors of inner dimension two.
[Kubjas and Metsälampi, Proposition 3.5](https://arxiv.org/html/2601.07658v1#S3.SS2)

**Theorem.** The problem is NP-hard even if every observed
entry is 1 or 3, each column observes at most three rows, each row occurs
in at most five columns, and a signed real rank-two completion always
exists. Every yes-instance in the reduction has an entrywise strictly
positive rank-two completion. When each column contains at most
two observations, all positive, every instance has an entrywise positive completion
of rank at most two.
Thus three is the smallest maximum column size at which feasibility can fail.
Membership in NP for arbitrary such masks remains open here. A separate
reduction gives a uniform error gap with at most nineteen observations per row.
A different exact reduction brings the row bound to four using observations
in $\{1,2,3\}$ and allows zeros in completed entries.
[Additive error gap](sparse-completion-gap.md) ·
[Four observations per row](four-observations-per-row.md)

## The threshold below three

Index the rows by distinct positive integers and give row $i$ the vector
$(s^i,s^{-i})$ for a common $s>1$. For any observed pair of distinct rows
$i,j$, the desired ratio of entries is positive. As $s$ grows, the ratios
$s^{i-j},s^{j-i}$ eventually lie strictly to either side of that ratio.
Choose one $s$ that works for the finitely many pairs. Positive combinations
of the two columns, restricted to these rows, attain every intermediate
ratio. Scaling the combination then fits both values. For singleton or
empty columns choose any positive factor column and scale if necessary.
The product of the two strictly positive factors gives the completion.

Cao, Liang and Valiant give the signed interpolation argument for two
observations per row in their first footnote. Transposing gives the
corresponding statement per column. The positive construction above
chooses the common row factors to make every interpolating coefficient
strictly positive. The three-by-three case of positive feasibility also
follows from the classification of Kubjas and Metsälampi.
[Cao, Liang and Valiant, footnote 1](https://proceedings.mlr.press/v202/cao23d/cao23d.pdf#page=1) ·
[Kubjas and Metsälampi](https://doi.org/10.1016/j.laa.2026.04.032)

## From an oriented graph to a partial matrix

Start with a loopless oriented graph $D$. Discard isolated vertices.
Create one row for each incidence of an arc and a vertex, so each arc
uses two distinct rows. Introduce one data column per arc with observation
1 on its tail row and 3 on its head row. Order the incidence rows at each
vertex arbitrarily. For each consecutive pair $x,y$ at that vertex create
a private row $z$ and a column with observations $3,3,1$ on $x,y,z$.
We will call all these incidence rows and private rows the *data rows*.
Send the graph with no arcs to the fully observed matrix with rows
$(1,1)$ and $(1,3)$, which is positive and has rank exactly two.

List the data rows as $x_1,\ldots,x_m$. For each $k$ add two fresh rows
$A_k,B_k$ and the columns in the following table. Each table entry gives
all of that column's observed positions and values.

| Column | Observed rows | Values | Range |
| --- | --- | --- | --- |
| $Z_k$ | $A_k,B_k,x_k$ | $1,1,1$ | $1\le k\le m$ |
| $S_k$ | $A_k,B_k$ | $1,3$ | $1\le k\le m$ |
| $P_k$ | $A_k,B_k,A_{k+1}$ | $1,1,1$ | $1\le k<m$ |
| $Q_k$ | $A_k,B_k,B_{k+1}$ | $1,1,1$ | $1\le k<m$ |

Each frame row $A_k$ or $B_k$ has at most one incoming observation, in
$P_{k-1}$ or $Q_{k-1}$ respectively, and at most four others in
$Z_k,S_k,P_k,Q_k$. An incidence row has one arc observation, one $Z$
observation, and at most two consecutive-pair observations. A private row
has two observations. The construction uses linearly many rows, columns,
and observed entries in the size of the graph.

## Reading a coloring from a nonnegative completion

Factor any proposed completion of ordinary rank at most two over the
reals and pad to dimension two if necessary. Denote each row factor by
a vector in $\mathbb R^2$ and each column factor by a linear functional.
At $A_k,B_k$ the columns $Z_k,S_k$ exhibit a nonsingular two-by-two minor,
so those two row vectors are independent. The functionals $P_k,Q_k$
and $Z_k$ agree on these two vectors, hence are identical. Consequently
$Z_k$ evaluates to 1 on both $A_{k+1}$ and $B_{k+1}$. The same holds for
$Z_{k+1}$, so independence at the next pair gives $Z_{k+1}=Z_k$.
Inductively there is one functional $h$ with value 1 at every data row.

For each consecutive pair of incidence rows at a vertex, its column takes
value 3 on both and 1 on its normalized private row. This functional
is independent of $h$, since a multiple of $h$ would take identical
values on all three rows. Agreement under the two independent functionals
forces equality of the two incidence row vectors. All incidences of each
original vertex therefore have the same vector. Restrict to one row per
vertex, retain all arc functionals, and append $h$. This is a nonnegative
rank-at-most-two completion of the dense-anchor graph instance. Every
retained entry is an entry in the given nonnegative completion, and the
appended column is all ones. The anchored graph equivalence now gives
a two-coloring of $D$ by acyclic induced subgraphs.
[Anchored-pair equivalence](anchored-pairs.md)

## Extending a coloring and constructing signed completions

From any acyclic two-coloring take the anchored construction on $[0,1]$. Each vertex has a parameter $t_v$ and each arc an affine function strictly
positive throughout $[0,1]$ with the prescribed observations. Give every
incidence row of $v$ the parameter $t_v$. For its consecutive-pair column
choose the private row parameter $e$ as an endpoint of $[0,1]$ different
from $t_v$. The unique affine function with $f(t_v)=3$ and $f(e)=1$
has its minimum on $[0,1]$ at $e$ and is everywhere positive. For every
$k$ put $A_k$ at 0 and $B_k$ at 1. Use the constant function 1 for
$Z_k,P_k,Q_k$ and $1+2t$ for $S_k$. Evaluating all functions at all row
parameters gives a strictly positive rank-two completion.

For an arbitrary input graph, take distinct rational parameters in $(0,1)$
for its vertices. Interpolate the two observations of every arc without
any sign constraint and complete the remaining columns exactly as above.
This always supplies a signed rank-two completion. The known NP-hardness
of acyclic two-colorability of oriented graphs finishes the reduction.
[Talla Nobibon et al.](https://doi.org/10.1287/ijoc.1110.0466)

## Scope and prior work

The prior-art check of 27 November 2026 compared exact nonnegative
rank-two completion, small observation degrees, sparse positive masks,
and bounded-degree dichromatic coloring. Kubjas and Metsälampi give a
cone criterion and a classification for three-by-three partial matrices.
Their Question 2 includes comparison of ordinary and nonnegative completion
for positive observations. Ganian et al. study finite-domain rank and
distinct-row completion. Picasarri-Arrieta bounds dichromatic number in
terms of in- and out-degrees. The reduction above places the degree
bound on the output matrix and can start from unrestricted oriented graphs.
This search located no prior theorem with the same hypotheses.
Historical priority remains open.
[Kubjas and Metsälampi](https://doi.org/10.1016/j.laa.2026.04.032) ·
[Ganian et al.](https://proceedings.mlr.press/v80/ganian18a.html) ·
[Picasarri-Arrieta](https://arxiv.org/abs/2301.04881)

Bihan and Spaenlehauer formulate positive matrix completion at a prescribed
rank in Problem 6.3. Their simplicial-complex construction prescribes a
zero/positive pattern and uses rank $n-d$, which depends on the complex.
Eisenberg-Nagy, Laurent and Varvitsiotis prove hardness at rank two for
positive semidefinite correlation completion. A single family of unit
vectors supplies both rows and columns of the Gram matrix in their problem.
Here the two factors of a rectangular matrix are chosen independently,
and all specified entries are positive.
[Bihan and Spaenlehauer, Proposition 6.4 and Example 6.5](https://arxiv.org/pdf/1510.05622#page=23) ·
[Eisenberg-Nagy, Laurent and Varvitsiotis, Theorem 3.3](https://arxiv.org/pdf/1203.6602#page=12)

## Independent review and reproducible check

An independent internal reviewer checked the frame minor, propagation of
the common functional, equality of incidence rows, extension at endpoints,
the observation counts and the scope of the hardness claim. The reviewer
found that the two-observation comparison needs the rank bound *at most two*.
For example, the fully observed two-by-two all-ones matrix has rank one. The explicit matrix for the graph with no arcs has rank exactly two.
The literature search did not settle historical priority.

The witness check enumerates all 729 oriented graphs on four labeled
vertices (including graphs with absent edges), constructs signed and
strictly positive completions in rational arithmetic, and checks every
observation and all degree bounds. The directed Paley tournament on
seven vertices and the bidirected triangle both fail an exhaustive acyclic
two-coloring check and admit the constructed signed completions. The script checks witnesses and degree bounds. Nonnegative infeasibility
of the two sparse matrices follows from the written reduction.
[Exact witness check](../examples/sparse_completion.py)
