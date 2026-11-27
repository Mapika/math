# Recognizing universally completable anchored pair masks

Mark Marosi and GPT · A human–AI collaboration

An input mask has one fully observed column and exactly two observations
in every other column. Rows and columns are finite. Call the mask universal
if every assignment of strictly positive real values admits an entrywise
nonnegative real completion of rank at most two.

**Theorem.** Recognizing universal masks is $\Pi_2^{\mathrm P}$-complete
under polynomial-time many-one reductions. Hardness holds even if each row
has at most six observations outside the anchor and each pair of rows
occurs at most twice. It also holds on **simple** row graphs of maximum
degree twelve, so no row pair needs to occur twice. Equivalently, deciding
whether the undirected dichromatic number of a simple graph is at most two
is $\Pi_2^{\mathrm P}$-complete. Requiring a strictly positive completed matrix
gives the same decision problem. Every assignment has a signed completion
of rank at most two.

This concerns only the pattern of observations. Deciding feasibility for
one positive rational assignment on such masks is NP-complete. The earlier
anchored-pairs theorem proves that the mask is universal exactly when every
orientation of its row multigraph admits a partition into two acyclic
induced subgraphs. A pair of parallel edges can be oriented oppositely and
then forms a directed 2-cycle. Orientations and vertex partitions have
polynomial size, and testing acyclicity takes linear time, giving the
upper bound. On a nonuniversal mask a failing assignment uses only 1 and 3.
[Anchored-pairs theorem](anchored-pairs.md)

## Quantified clauses and the orientation of a variable

Use the published $\Pi_2^{\mathrm P}$-complete problem of determining
whether every assignment of Boolean variables $X$ extends to an assignment
of $Y$ under which every three-variable clause contains both truth values.
One may take all literals positive, each clause on three distinct variables,
and the incidence hypergraph linear. Each universal variable occurs once and
each existential variable occurs three times.
[Döcker, Dorn, Linz and Semple](https://doi.org/10.1016/j.tcs.2020.04.003)

Use one separate triangle for each clause. Its vertices represent the three
variable occurrences. For each universal variable construct a separate
eight-vertex graph. Four vertices $p,q,r,s$ represent a common reference
bit $R$. Include the edges $pq$ and $rs$, and the four paths
$$
 q-a-r,\qquad s-b-p,\qquad q-c-s,\qquad r-e-p .
$$
The two vertices $a,b$ carry the variable bit $X$, and $c,e$ carry its
opposite. Every variable has the same bit as each of its occurrence
vertices. All copies of $R$ are required to agree across graphs. Interpret
$X=R$ as false, and $X\ne R$ as true. The positive not-all-equal clauses
are invariant under a global color swap.

When $X=R$, the only possible monochromatic cycle in this graph is
$C_0=pqarsbp$. When $X\ne R$, the only one is $C_1=pqcsrep$.
In either case the two unused internal vertices are isolated in their
color class. Read both cycles starting with $p,q$. They traverse $rs$
in opposite directions. Thus there is no orientation in which they are
both directed cycles, even allowing either cyclic direction in each.
Every orientation consequently permits at least one choice of $X$.
Conversely, to forbid either choice, orient its associated cycle cyclically
and orient the four remaining edges arbitrarily. These facts hold separately
for every universal variable.

## Fixing copies and proving both implications

For each variable and for the reference, join all its prescribed vertices
by a tree of maximum degree three. Use distinct auxiliary vertices, put
the prescribed vertices at leaves, and replace each tree edge by two
parallel edges. Empty groups are omitted. For a one-vertex group the tree can be omitted. Each
group with at least two vertices can start from any tree of maximum degree
three having the required number of leaves. Choose an auxiliary root (if
needed subdivide an edge), and subdivide the last edge to each leaf once
when necessary. The parities of the root-to-leaf paths now realize all
the prescribed signs. In a coloring that is proper on the tree, the
root bit determines all the required literal colors. Conversely either
root bit extends to the entire tree with those prescribed parities.
The tree for a variable connects its occurrences and, for a universal
variable, its four internal vertices $a,b,c,e$. The reference tree
connects the four outer vertices of every variable graph.

If the quantified formula is true, orient the row multigraph arbitrarily.
Choose a reference bit. In each universal-variable graph choose any permitted
value, then extend those values to the existential variables using the
quantified formula. Color all tree vertices by parity and assign the
prescribed bits in each triangle and variable graph. Every doubled edge
has opposite-colored endpoints. A monochromatic directed cycle must
therefore stay in one connected component of the single edges. Those
components are the disjoint triangles and the disjoint eight-vertex
graphs. Every triangle has both colors, and the selected variable values
avoid their monochromatic directed cycles. This is a two-class acyclic
partition.

If the formula is false, choose a universal assignment that has no
satisfying extension. Orient all doubled pairs in opposite directions.
Every acyclic partition must then be proper on the underlying forest,
so its leaf bits have the specified parities. In each universal graph
orient the six-cycle for the *other* truth value cyclically. This forces
the falsifying universal assignment relative to the color of the
reference. Orient every clause triangle cyclically. An acyclic partition
would then supply a satisfying existential assignment, a contradiction.

A vertex in a triangle has two single edges. An internal vertex on one
of the length-two paths has two, and an outer variable-graph vertex has
three. Each such vertex is a leaf in its tree and receives at most two
more incident edges counting multiplicities. Auxiliary vertices have at
most three doubled neighbor pairs and no single edges. Thus the maximum
degree counting multiplicity is six. The entire construction has size
linear in the input formula. Replacing every graph edge by one pair
column and adding a full anchor gives the claimed matrix result.

## Eliminating parallel edges

Given a doubled pair $xy$, remove both edges and insert a fixed simple
graph with terminals $x,y$. Its other vertices form a six-vertex clique
partitioned into triples $A,B$. Join $x$ to each vertex of $A$, join $y$
to each vertex of $B$, and include the edge $xy$. Use six fresh interior
vertices for each replacement.

**Opposite terminal colors always extend.** Take any orientation of the
graph. Form the $3\times3$ binary matrix of directions between $A$ and
$B$. There is a cell $(i,j)$ such that the other two entries of row $i$
are equal and the other two entries of column $j$ are equal.

To prove this binary fact, first suppose every row and column is
nonconstant. Mark the unique minority cell of each row and of each
column. If no cell is marked twice, six cells have exactly one mark.
A cell has one mark exactly when its row majority and column majority
differ. If $k$ rows have majority one, the whole array has $3+k$ ones,
so $k$ columns also have majority one. The number of cells whose two
majorities differ is $2k(3-k)\le4$, a contradiction. A double mark
gives the required cell. When a row and a column are both constant,
their intersection works. In the remaining case transpose and
complement the entries if necessary so there is an all-zero row and
all columns are nonconstant. A column with two ones works at that row.
Otherwise each column has one one, and the other two rows complement
one another. If they are constant, choose a cell in the all-one row.
If they are nonconstant, their minorities occur in the same column.
Its unique one lies in a minority position of its row and column.
This proves the fact for every binary matrix.

For this cell the triple $\{A_i\}\cup(B\setminus\{B_j\})$, where $A_i$
denotes the single selected vertex, is transitive because the two cross
directions incident to $A_i$ agree. The complementary triple is
transitive for the same reason at $B_j$. Give the former triple the
color of $x$ and the latter the prescribed color of $y$. In the first triple only $A_i$
neighbors $x$, and in the second only $B_j$ neighbors $y$. Adding
each terminal to its triple therefore preserves acyclicity.

**One orientation forces opposite colors.** Start with the seven-vertex
Paley tournament on $\mathbb Z/7$, orienting $u\to v$ when $v-u$ lies in
$\{1,2,4\}$. This well-known tournament has no transitive four-set. The three
outneighbors of each vertex form a directed triangle,
whereas the source of a transitive four-set has three mutually
transitive outneighbors. Consequently it has no partition into two
acyclic classes. Split vertex zero into $x,y$, retaining all its incoming
arcs at $x$ and outgoing arcs at $y$, and put the arc $x\to y$ between
them. The remaining six vertices form the clique of the proposed graph.
If $x,y$ had the same color, contracting $x\to y$ would yield an acyclic
partition of the tournament. Indeed a monochrome tournament cycle through
zero lifts to a monochrome cycle through $x\to y$, and every other cycle
is unchanged. This proves the claim. Vertex splitting of this kind is the
inverse of contracting an arc whose tail has unique outneighbor and whose
head has unique inneighbor. The new requirement in this application is
extension of a prescribed opposite pair for *every* orientation.
[Paley tournament and dicoloring](https://lucaspicasarri.github.io/phd/manuscript.pdf) ·
[Directed butterfly contraction](https://doi.org/10.1002/jgt.22844)

Now replace all doubled pairs in the multigraph construction. On a true
formula fix an arbitrary orientation of the resulting simple graph.
Use the preceding truth-assignment argument on the single edges to color
the original vertices, choosing opposite colors on all former doubled
pairs. Extend each replacement independently by its first property.
A monochromatic simple cycle cannot enter one replacement through one
terminal and leave through the other since those colors differ. A cycle
using only one of its terminals either stays inside the replacement or
stays outside it. Thus the assembled partition is acyclic. For a false
formula give every replacement its forcing orientation and orient the
remaining edges as above. Every partition would then satisfy the same
contradictory constraints as before. A port has at most three original
single edges and one former doubled pair, giving degree at most seven.
An auxiliary tree vertex meets at most three replacements of terminal
degree four, and the six interior vertices each have degree six. The
maximum simple degree is twelve.

## Prior work and scope

The prior-art check on 27 November 2026 covered undirected dichromatic
number, the maximum over orientations, quantified directed acyclic
coloring, matrix mask recognition, and positive nonnegative rank-two
completion. The undirected dichromatic number of a simple graph is an
established invariant. The planar version of the all-orientations
question is Neumann-Lara's two-color conjecture. Existing NP-hardness
for a specified orientation has a different quantifier. Our simple graphs
contain six-vertex cliques, so the reduction gives no planar hardness
result. Steiner studied extending precolorings of edges and triangles
on planar graphs subject to the planar conjecture. Our opposite-color
extension is unconditional for the particular nonplanar split graph.
Searches included “upper dichromatic number,” vertex arboricity, quantified
orientation complexity, split-vertex digon replacements, and Paley
tournament precoloring. The published
matrix-completion work asks which masks preserve rank-two feasibility
with nonnegativity and gives geometric criteria and small-mask results.
The authors' computation repository and issues and pull requests in
all states for the project were checked. Historical priority remains
unverified. [Erdős, Gimbel and Kratsch](https://doi.org/10.1002/jgt.3190150604) ·
[Steiner](https://dmtcs.episciences.org/articles/7040/download) ·
[Aboulker, Havet, Knauer and Rambaud](https://doi.org/10.37236/10223) ·
[Kubjas and Metsälampi](https://doi.org/10.1016/j.laa.2026.04.032) ·
[Authors' computations](https://github.com/kaiekubjas/geometry-of-low-nonnegative-rank-matrix-completion)


## Verification

An independent reviewer checked the multigraph reduction. The strongest
objection concerned monochromatic cycles joining different components
through the common reference tree. Every tree edge joins opposite colors
in the constructed partition. Orienting the two copies oppositely forces
this in every partition of the adverse orientation. The reviewer verified
that of the 1,024 single-edge orientations of one variable graph, 960 allow
both values, 32 force each value, and none forbid both. The global reference
color can be flipped without changing the truth of a not-all-equal clause.

The simple-graph proof was separately challenged on two points. First,
forcing opposite colors in one orientation must be compatible with
extending opposite terminal colors in *every* orientation. The
three-by-three matrix lemma supplies an explicit partition for each
orientation. Independently enumerating the 512 direction arrays
gave 234 with one qualifying cell, 240 with three, 36 with five,
and two with nine. Second, cycles could conceivably cross the
interior of a replacement. Any such monochromatic simple cycle would
need two distinct terminals of the same color. The reviewer verified
that in the forcing orientation six partitions realize each ordered
opposite pair and none realize equal terminal colors. The two
constructions passed independent internal adversarial review. External
peer review and historical priority remain unconfirmed.
[Exact finite verification](../examples/universal_anchored_masks.py)
