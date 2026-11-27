# Four observations per row suffice for hardness of exact nonnegative rank-two completion

Mark Marosi and GPT · A human–AI collaboration

**Theorem.** It is NP-hard to decide whether a partial matrix
has an entrywise nonnegative real completion of rank at most two, even
when its observations belong to $\{1,2,3\}$, every row has degree at
most four, every column has degree at most three, and a signed real
rank-two completion is guaranteed. Equivalently this tests for an exact
fit by two nonnegative factors of inner dimension two. Every nonempty
instance of the reduction forces unobserved zeros, including yes-instances.
The five-observations-per-row construction gives strictly positive
yes-completions and uses the smaller alphabet $\{1,3\}$.
[Five-by-three bound](sparse-completion.md) ·
[Equality of ordinary and nonnegative rank for nonnegative rank-two matrices](https://arxiv.org/html/2601.07658v1#S3.SS2)

## A three-row block with two available directions

Use disjoint copies of the partial matrix
$$
 B=\begin{pmatrix}1&1&1\\1&2&3\\2&1&*\end{pmatrix}.
$$
The northwest minor has determinant one. Replacing the star with $x$
gives determinant $x$, so $x=0$ in every rank-at-most-two completion.
Call the last row and column of each block its exposed row and column.
They already have two observations each. In a nonnegative factorization
of any completion the corresponding vectors are nonzero and have zero
inner product. In dimension two they lie on opposite coordinate axes.
Color the block by the axis occupied by its exposed row.

For extension, the following row and column factors realize the block:
$$
 W=\begin{pmatrix}2/5&1\\1/5&3\\1&0\end{pmatrix},
 \qquad H=\begin{pmatrix}2&1&0\\1/5&3/5&1\end{pmatrix}.
$$
One may place its exposed row on either coordinate axis with any
prescribed positive magnitude $u$, and its exposed column on the
other with any prescribed positive magnitude $v$. Indeed, multiply
$W$ on the right by $\operatorname{diag}(u,1/v)$ and $H$ on the left
by its inverse, then permute the two latent coordinates if necessary.
Different blocks use their own choices. Assemble all resulting rows
and columns into a single factorization, whose unobserved cross entries
are given by their scalar products.

## Encoding a hypergraph

Bicoloring the vertices of a linear, 3-uniform, 4-regular hypergraph
so every hyperedge contains both colors is NP-complete. The published
hardness holds even under an additional promise giving the partition
of the edges into four perfect matchings. We need only that each edge
has three distinct vertices and each vertex occurs four times.
[Darmann, Döcker and Dorn](https://arxiv.org/abs/2412.03395)

Send the empty input to a single copy of $B$, a yes-instance of rank
exactly two. For every other input and each vertex make a full binary tree of depth two with one block at
each of its seven nodes. Identify its four leaves with the four
occurrences of the vertex. For each parent and each of its two children,
observe the entry in the parent's exposed row and child's exposed column
with value one. The positive observation forces the parent's row axis
to equal the child's column axis. The colors of a parent and child
therefore differ. All four leaves have their vertex root's color.

For each hyperedge, order its three occurrence leaves cyclically. For
each of the three directed pairs $i\to j$ in the cycle, introduce one
fresh column observing value 1 on the exposed row of $i$ and value 3
on the exposed row of $j$. These columns have two observations each.
If the three leaves have the same color, their positive axis magnitudes
$u_i$ must satisfy $u_j=3u_i$ around the cycle. This is impossible.
Every nonnegative completion therefore yields a hypergraph bicoloring.

Conversely, assign the colors from a bicoloring to the root and leaf
blocks, and their opposites to the intermediate nodes. In every
hyperedge precisely two leaves have a common color. On their shared
directed edge give the tail magnitude 1 and head magnitude 3. Give
the third leaf magnitude 1. Every occurrence leaf belongs to just one
clause, so these assignments are compatible. Give nonleaves row
magnitude one. For each nonroot block prescribe its column magnitude
as the reciprocal of its parent's row magnitude. Choose column magnitude
one at each root. All tree observations now hold. A cycle column on
two different axes can fit its positive values independently. On the
same-color pair, choose the active coordinate equal to one and choose
any nonnegative other coordinate. The block construction thus supplies
a nonnegative completion.

A nonleaf exposed row is used for two tree edges. A leaf exposed row
is used for two cycle columns. Each exposed column is used for at most
one tree edge. All unexposed rows and columns have degree three. Along
with the internal observations this gives maximum row degree four and
maximum column degree three. There are seven blocks per vertex and
three additional columns per hyperedge.

## A signed rank-two completion for every input

Assign a pairwise distinct integer $t_i$ to every block and prescribe
its exposed row to be $r_i=(1,t_i)$. Prescribe its exposed column to
be $c_i=\lambda_i(-t_i,1)^T$, where a root has $\lambda_i=1$ and a
nonroot with parent $j$ has $\lambda_i=1/(t_j-t_i)$. Then $r_i c_i=0$
and every required $r_j c_i=1$ holds. For each block choose a row
$s_i$ with $s_i c_i=1$, for example $(0,1/\lambda_i)$. The matrix
$T_i$ with rows $r_i,s_i$ is invertible because $r_i\ne0$, $r_ic_i=0$
and $s_ic_i=1$. Moreover $e_1^T T_i=r_i$ and $T_i c_i=e_2$.
Multiplying the prototype factors by $T_i$ and its inverse realizes
exactly these exposed vectors. Each cycle column on distinct
parameters solves a nonsingular two-by-two rational interpolation
problem. The assembled signed product has rank exactly two by the
northwest minor of any block.

## Prior work and scope

The search of 27 November 2026 included positive matrix-completion
hardness with bounded observation degrees, forced missing zeros,
nonnegative factor supports, graph bicoloring and sparse rank-two
completion. Kubjas and Metsälampi's three-by-three classification
covers the local block mask. A zero inner product of two nonnegative
vectors forcing disjoint supports is elementary. The hardness argument
uses these facts to encode hypergraph bicoloring. An existing rank-two
PSD completion hardness result requires Gram vectors of unit length.
No earlier statement with the degree bounds, positive alphabet and
unconditional signed feasibility above was located. Historical priority
remains unverified. A later construction attains the same degree bounds
with the two observation values one and the golden ratio. Row degree three,
a two-value rational alphabet at degree four, and a uniform error gap
at degree four remain open here. [Two observation values](two-observation-values.md)
[Kubjas and Metsälampi](https://doi.org/10.1016/j.laa.2026.04.032) ·
[PSD completion hardness](https://arxiv.org/abs/1203.6602)

## Independent review and checks

An independent internal reviewer verified the bicoloring source, zero
constraint, two independent port magnitudes, tree parity, local
three-cycle, observation degrees and signed changes of basis. The
strongest concern was interference between the same-color pair's
relative magnitudes and the tree observations. Each occurrence is in
one hyperedge, and a tree edge constrains its child's *column* magnitude,
which can be chosen independently of that child's row magnitude.
The reviewer also identified the empty hypergraph as an edge case for
the rank-exactly-two promise. Its explicit one-block image resolves it.

An exact rational implementation verified the degree counts and all
1,050 observations in signed and nonnegative witnesses for a positive
15-vertex instance. It also verified all 1,470 observations of a signed
witness for three Fano planes connected by matching triples. Each Fano
plane obstructs a bicoloring, as checked on all 128 colorings of its
seven vertices. Both test inputs are linear, 3-uniform and 4-regular.
Infeasibility of the second partial matrix uses the proved reduction.
[Exact checker](../examples/four_observations_per_row.py)
