# Rank-two completion with a positive anchor column and pairs of observations

Mark Marosi and GPT · A human–AI collaboration

Suppose a matrix has one fully observed column of positive entries. Each
other column has at most two observed entries, all strictly positive. There
are finitely many rows and columns. Associate a loopless multigraph to the
mask, with one vertex per row and one edge per column that observes two rows.
We first characterize exact completion, then give a hardness result that
allows error in the observed entries.

**Theorem.** Every assignment on this mask has a real completion of rank at
most two. Every assignment has a nonnegative rank-at-most-two completion
if and only if *every orientation of the row multigraph admits a partition
of its vertices into two sets, each inducing an acyclic digraph*. On such
masks every assignment even admits an entrywise positive completion of
rank at most two. On any other mask, a failing assignment uses only 1 and 3.

The minimum number of acyclic color classes of a digraph is its
*dichromatic number*. For a simple graph the maximum over all orientations
is its undirected dichromatic number. Here parallel edges may be oriented
independently, so a pair of opposite arcs creates a directed cycle of length
two. Multiplicities greater than two impose exactly the same universal
condition as multiplicity two. [Neumann-Lara, acyclic colorings](https://fpsac-archive.github.io/FPSAC99/ARTICLES/41Lara.pdf) ·
[Undirected convention](https://dmtcs.episciences.org/articles/7040/download)

For an input mask of arbitrary size, recognizing this universal property
is $\Pi_2^{\mathrm P}$-complete even when each pair of rows is observed
together only once. [Complexity of universal masks](universal-anchored-masks.md)

## The affine description

Divide each row by its anchor entry. This invertible positive scaling
preserves rank, entrywise signs and existence of nonnegative
factorizations. A rank-at-most-two column space containing the all-ones
vector lies in the span of that vector and a vector $t$. Thus the entries
of column $j$ have the form $f_j(t_i)$ for an affine real function $f_j$.
Conversely, any such representation gives rank at most two. With distinct
$t_i$ every pair observation has a unique affine interpolant, regardless
of its signs. Constant functions suffice for singletons and empty columns.

When $t$ is nonconstant, translate and rescale it so that its extreme
coordinates are 0 and 1. Nonnegativity of a column is then equivalent to
$f_j(0),f_j(1)\ge 0$. This also gives a nonnegative factorization
directly. Row $i$ of the left factor is $(1-t_i,t_i)$ and column $j$ of
the right factor is $(f_j(0),f_j(1))^T$. Constant columns cover the
rank-one case. The equality of nonnegative and ordinary rank at rank at
most two is a general known result. [Kubjas and Metsälampi, Proposition 3.5](https://arxiv.org/html/2601.07658v1#S3.SS2)

## From an acyclic partition to a positive completion

For each pair with unequal normalized observations, orient its edge
$i\to j$ from its smaller value $u$ to its larger value $v$. Equal
observations use a constant column. Orient any such unused edges arbitrarily
when applying the universal hypothesis. Divide the vertices into two acyclic
classes. Within each class choose positive integer labels $h_i$ decreasing
strictly along each arc. For instance, let $h_i$ be one plus the maximum
length of a directed path starting at $i$ in the class.

Choose $0<\delta<1/2$ small enough that
$\delta/(1-\delta)<u/v$ for every unequal pair. In the first class set
$t_i=\delta^{h_i}$, and in the second set $t_i=1-\delta^{h_i}$.
Consider an arc $i\to j$ whose tail lies in the first class. For an
internal arc, $t_i/t_j\le\delta<u/v$. For a crossing arc,
$t_i/t_j\le\delta/(1-\delta)<u/v$. In both cases $t_i<t_j$, and
the increasing affine function satisfying $f(t_i)=u$, $f(t_j)=v$ has
$f(0)=(t_j u-t_i v)/(t_j-t_i)>0$. It is positive throughout $[0,1]$.
Reflection $t\mapsto1-t$ proves the claim for tails in the second class.
All remaining columns use positive constants. This construction works for
any data whose induced arcs have such a partition.

## From a completion to an acyclic partition for separated values

Fix any orientation. Give its tails value 1 and heads value 3, take anchor
entries one, and fill singleton observations with one. At an arc the two
row coordinates must differ. In a nonnegative completion, if $t_i<t_j$,
evaluating the affine interpolant at 0 gives $3t_i\le t_j$. If $t_i>t_j$,
evaluation at 1 gives $3(1-t_i)\le1-t_j$. Partition the rows into those
with $t_i\le1/2$ and those with $t_i>1/2$. Within the first class every
arc points to increasing $t$, because the reversed inequality would have
left side at least $3/2$ and right side at most 1. In the second class
every arc points to decreasing $t$ by the analogous argument. Both classes
are acyclic. When there are no arcs this conclusion is immediate. Together
with the previous construction this proves the theorem and gives an
equivalence for each *individual oriented instance* with values 1 and 3.

## Four rows

A four-row mask admits a failing assignment exactly when its row multigraph
contains one of the following patterns, keeping the indicated multiplicities.

1. A triangle with at least two copies of every edge.
2. A three-leaf star with at least two copies of each spoke and at least one
   edge between each pair of leaves.

Orient the doubled edges in both directions. The first pattern would need
three distinct colors. The second forces all three leaves into the class
opposite the center, where the three leaf edges can be oriented in a cycle.

For the converse let $B$ be the simple graph of pairs observed at least
twice. If it contains a triangle, the first pattern is present. Otherwise
$B$ is bipartite since an odd cycle on four vertices would be a triangle.
If $B$ admits a proper coloring with two vertices in each class, every
orientation has two acyclic classes. The only possible cycle on two vertices
would require a doubled edge in that class. Every disconnected bipartite
graph on four vertices has a balanced coloring: for a component of size
three use the isolated vertex to balance it, and components of size at most
two can be balanced jointly. A connected bipartite graph with unbalanced
classes is exactly the three-leaf star. The three leaves then induce a
simple graph. If they have no triangle their induced orientations are
acyclic. Otherwise the second pattern is present. This proves the list.

## Individual positive data and complexity

For arbitrary rational pair values there is a finite exact linear
feasibility test once the order of the $t_i$ is specified. Guess a weakly
increasing ordering, allowing tied adjacent coordinates. Use $0\le t_i\le1$.
For each unequal pair with $i$ earlier than $j$ and normalized observations
$u$ and $v$ respectively, impose
$$
t_i<t_j,\qquad t_j u-t_i v\ge0,\qquad
 (1-t_i)v-(1-t_j)u\ge0.
$$
The last two inequalities come from the affine interpolant at 0 and 1.
Equal observations need no constraint. Any nonconstant completion can have
its coordinates normalized to these bounds, and any feasible solution
constructs a nonnegative completion. Replacing all strict order gaps by a
common slack $\epsilon$ and maximizing it with $0\le\epsilon\le1$ tests the
strict inequalities by rational linear programming. With no unequal pair
all columns may be taken constant. Thus a permutation and a polynomial-time
LP check establish membership in NP.

**Corollary.** Deciding existence of a nonnegative rank-at-most-two
completion for the anchored inputs above is NP-complete. It is NP-complete
even on inputs whose anchor is all ones and whose remaining columns each
observe a 1 and a 3, with each unordered pair of rows used at most once.
Every input in this reduction admits a
signed rank-at-most-two completion. Starting from a directed graph, take
one row per vertex and one pair column per arc. The two implications above
identify feasibility with directed 2-colorability. The graph-to-matrix map
has polynomial size. Bokal et al. prove that deciding this coloring problem
is NP-complete. Talla Nobibon et al. prove the same hardness for oriented
graphs, where at most one arc joins any unordered vertex pair. This gives
the restriction on row pairs. For the discrete inputs, a partition and topological orders
alone certify a yes-instance. This corollary concerns exact completion as
the number of rows and columns grows. [Bokal et al., Theorem 3.1](https://www.sfu.ca/~mohar/Reprints/2004/BM04_JGT46_Bokal_DigraphCircular.pdf) ·
[Talla Nobibon et al., oriented graph hardness](https://doi.org/10.1287/ijoc.1110.0466)

**An additive error gap.** The same reduction separates exact yes-instances
from instances having no nonnegative rank-two fit within absolute error
$1/10$ on every observed entry, including the anchor. Indeed a proposed fit
within this tolerance has anchor entries in $[0.9,1.1]$. Normalize by its own
anchor. At any encoded arc, the ratio of the fitted head observation to
the fitted tail observation is bounded below by
$$
\frac{(3-0.1)(1-0.1)}{(1+0.1)^2}=\frac{261}{121}>2.
$$
The half-interval argument then forces a two-coloring just as it did for
ratio three. On a no-instance such a fit cannot exist. This proves NP-hardness
for the stated promise gap in maximum observed-entry error.

## Prior work and checks

The search on 27 November 2026 covered the published rank-two completion
question, anchored pairwise ratios, partial nonnegative factorizations,
dichromatic-number connections and complexity of exact rank-two completion.
Kubjas and Metsälampi give a general nested-polytope description for partial
data and classify three-by-three patterns. Question 2 asks for masks for
which ordinary and nonnegative rank-two completion agree, including for
strictly positive observations. Cao, Liang and Valiant study statistical
recovery from pairs of observations and point out the flexibility of signed
rank-two interpolation. Vandaele's hardness result concerns minimizing
Frobenius error on a fully observed matrix. The decision problem here asks
for an exact fit on a sparse set of observed entries. Bokal et al. and
Talla Nobibon et al. supply the graph hardness results.
Searches in the pinned Formal Conjectures tree and the public issues and
pull requests of Formal Conjectures and Open Math Agents found no prior
proof of this anchored equivalence. Historical priority remains open.
[Published Question 2, p. 32](https://aaltodoc.aalto.fi/server/api/core/bitstreams/29ad6e22-50ce-4e4d-8fb6-c021712a3416/content#page=32) ·
[Cao, Liang and Valiant](https://proceedings.mlr.press/v202/cao23d.html) ·
[Vandaele, rank-two approximation](https://arxiv.org/abs/2610.21874)

For four rows an exact rational plane-arrangement check independently asks
which subsets of the twelve arcs with observations 1 and 3 are feasible.
After sorting and normalizing the four coordinate values to $0,x,y,1$, the
test samples the interior, boundary and vertices of the arrangement where
$t_i=t_j$ or $3t_i-t_j$ equals 0 or 2. It allows tied coordinates whenever
the observations permit them. Exactly 3,853 of 4,096 digraphs are feasible,
matching the acyclic-partition test. Enumerating all 729 labeled multiplicity
patterns with each of the six pairs absent, single or double gives 97 failing
patterns, exactly those containing one of the two obstructions above.
[Exact four-row check](../examples/anchored_pairs.py)

An independent reviewer checked both directions of the reduction, including
equal row parameters and the case where the measured anchor entries also
have error. Lean verifies that a value ratio greater than two forces
opposite row orders on the two halves of the parameter interval, and that
the ratio stays greater than two with additive error at most $1/10$ on
the two entries and their two anchors. The graph reduction and its
complexity consequences are written proofs. [Lean inequalities](../Unsolved/Papers/AnchoredPairSeparation.lean)

Related hardness results cover weighted low-rank Frobenius approximation,
rank-one approximation in the max norm, and completion with a positive
semidefinite or bounded-norm constraint. In the reduction here, every
instance has a signed rank-at-most-two completion, and unobserved
entries may be arbitrarily large. [Gillis and Glineur](https://doi.org/10.1137/110820361) ·
[Gillis and Shitov](https://arxiv.org/abs/1706.00078) ·
[MFCS 2025](https://doi.org/10.4230/LIPIcs.MFCS.2025.37)
