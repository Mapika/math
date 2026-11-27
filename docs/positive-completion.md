# Rank-two matrix completion with three rows and positive observations

Mark Marosi and GPT · A human–AI collaboration

An observation mask is **good for positive data** if every strictly
positive assignment to its observed entries that has a real completion of
rank at most two also has a completion of nonnegative rank at most two.
The number of columns is finite. A pair column specifies exactly two rows.

**Theorem.** A three-row mask is good for positive data exactly when it
avoids these two configurations, up to row and column permutations.
Select whole columns and keep their observation masks.

1. Two full columns and one pair column.
2. One full column and two pair columns of each type $12,13,23$.

For every good mask, one can choose a completion with all entries strictly
positive and ordinary rank at most two. Every nonnegative matrix of rank
at most two has nonnegative rank at most two. This equality follows, for
example, by normalizing each nonzero column to have coordinate sum one
and taking the two endpoints of the resulting segment.
[Kubjas and Metsälampi, Proposition 3.5](https://arxiv.org/html/2601.07658v1#S3.SS2)

For four rows and arbitrary finite width, a separate classification gives
17 minimal bad masks up to row permutations, with sharp maximum
witness width ten. [Four-row classification](four-row-completion.md)

## Two witnesses

For configuration 1, take the full columns $(2,1,1)$ and $(3,2,1)$.
They span the plane $x_1=x_2+x_3$. A third column $(1,3,?)$ must have
$x_3=-2$ in every completion of rank at most two. Thus a signed completion
exists and every such completion contains a negative entry.

For configuration 2, take the full column $(1,1,1)$. On each of the three
pair types observe $(1,3)$ and $(3,1)$ in their two coordinates. All six
pairs have a signed completion in $2x_1=x_2+x_3$, since every coefficient
in that plane equation is nonzero. Suppose instead that there were a
nonnegative completion of rank at most two. Its columns lie in a plane
through the origin containing $(1,1,1)$. A nonzero normal to this plane
has both a positive and a negative entry, because its coordinates sum to
zero. After changing its sign and choosing a singleton sign, write the
equation as $x_i=a x_j+b x_k$ with $a,b\ge0$ and $a+b=1$. A pair with
$x_i=1,x_j=3$ forces $a\le1/3$. Likewise $b\le1/3$. This contradicts
$a+b=1$. The argument includes normals with a zero coordinate.

Lean verifies a signed factorization for this seven-column assignment and
proves that every completion with nonnegative missing entries has ordinary
rank three. [Lean certificate](../Unsolved/Papers/PositiveCompletionObstruction.lean)

To extend either witness to an arbitrary larger mask, take every additional
column to be a copy of a positive full witness column and retain its
observed coordinates. This extends the signed completion and the
nonnegative obstruction restricts to the original columns.

## Good masks

**No full column.** Use $x_1=\delta(x_2+x_3)$ for a sufficiently small
$\delta>0$. Specifically, take $\delta$ smaller than every observed
$x_1/x_2$ from type $12$ and every $x_1/x_3$ from type $13$. There are
finitely many positive ratios. Type $12$ then permits the positive missing
entry $x_3=x_1/\delta-x_2$ and type $13$ works in the same way. Type
$23$ gives $x_1>0$ directly. A singleton is a suitable positive multiple
of $(2\delta,1,1)$ and an empty column can use that vector itself.

**At least two full columns.** Avoiding configuration 1 forces every
remaining column to be full, a singleton or empty. A signed completion
forces the span of the full columns to have dimension at most two.
Positive multiples of any one full column fit all the singletons and
empty columns while staying in that span.

**Exactly one full column.** Scale the rows by positive constants to
make that column $(1,1,1)$. Avoiding configuration 2 means some pair
type, say $ij$, occurs at most once. Order $i,j$ so that the lone
observation, if present, satisfies $x_i\ge x_j$. Let $k$ be the third
row. Choose $0<b<1$ strictly smaller than all the observed ratios
$x_i/x_k$ for type $ik$. Put $a=1-b$ and use $x_i=a x_j+b x_k$.
For an $ij$ pair, $x_i-a x_j>0$ because $a<1$. For an $ik$ pair,
$x_i-b x_k>0$ by construction. Each gives a positive missing entry.
Pairs of type $jk$ also give $x_i>0$, and the normalized full column or
a positive multiple of it fills every empty column and singleton. Undo
the row scaling.

## A test for individual assignments with one full column

Normalize the full column as above. Let $L_{ij}$ be the minimum observed
ratio $x_i/x_j$ over columns of type $ij$, with value $+\infty$ for an
absent pair type. A nonnegative completion of rank at most two exists
exactly when, for at least one $i$ with other indices $j,k$,

$$
L_{ij}+L_{ik}\ge1.
$$

Indeed, the normal argument for configuration 2 gives a plane of the
form $x_i=a x_j+b x_k$ with $a,b\ge0$ and $a+b=1$. Nonnegativity forces
$a\le L_{ij}$ and $b\le L_{ik}$. Conversely, the displayed inequality
and positivity of both minima allow $a,b>0$ obeying these bounds and
summing to one. Completing each pair by solving the plane equation
now gives a nonnegative entry. Singletons and empty columns use the
full column as before. For a strictly positive completion the analogous
condition is $L_{ij}+L_{ik}>1$. With strict inequality one can choose
both coefficient bounds strict. Conversely, if a strictly positive
completion uses both coefficients positive, every observed ratio exceeds
the corresponding coefficient. If one coefficient vanishes, the other
equals one and its bound is at least one, while the remaining bound is
positive.

For example, observe $(1,2)$ and $(2,1)$ on every pair type and use the
full column $(1,1,1)$. All six directed minima are $1/2$. A nonnegative
completion exists at equality, and every completion of rank at most two
has at least one entry that is zero or negative.

For four columns only configuration 1 fits. Exactly two full columns
give $\binom42(7^2-4^2)=198$ bad labeled masks. Exactly three give
$4\cdot3=12$ more. Thus **3,886 of the 4,096** labeled masks are good
for strictly positive observations.

## Prior work and checks

On 27 November 2026 we checked the authors' preprint and journal paper,
their code repository, the pinned formal-conjectures tree, and public
issues and pull requests in formal-conjectures and Open Math Agents. We
searched positive observations, three-row rectangular masks, partial
positive matrices and rank-two signed versus nonnegative completion.
Kubjas and Metsälampi classify $3\times3$ masks allowing observed zeros.
Their Example 3.7 notes that the mask with all three diagonal entries
missing requires at least two observed zeros for failure. In the journal
version, Remark 3.8 also handles two missing entries in different rows
and columns with positive data and credits Greg Blekherman for a more
general diagonal argument. Together with their one-missing-entry examples,
these results already give the positive classification for three columns.
The seven-column obstruction and the proof at arbitrary width go beyond
that case. [Kubjas and Metsälampi, Remark 3.8](https://aaltodoc.aalto.fi/server/api/core/bitstreams/29ad6e22-50ce-4e4d-8fb6-c021712a3416/content#page=11)

The published paper asks about strictly positive observations in §6, Question 2 (printed p. 112). Table 1, row 2 (p. 85), answers a different question by giving a counterexample to the unrestricted implication. [Published Table 1](https://aaltodoc.aalto.fi/server/api/core/bitstreams/29ad6e22-50ce-4e4d-8fb6-c021712a3416/content#page=5)
Our result treats the three-row, rank-at-most-two case at every finite
width. We found no published statement of this classification.
[Published Question 2, PDF p. 32](https://aaltodoc.aalto.fi/server/api/core/bitstreams/29ad6e22-50ce-4e4d-8fb6-c021712a3416/content#page=32) ·
[Theorem 3.6 and Example 3.7](https://arxiv.org/html/2601.07658v1#S3.SS2) ·
[Authors' code](https://github.com/kaiekubjas/geometry-of-low-nonnegative-rank-matrix-completion)

An exact plane-arrangement sweep tested all partial arrays with observed
entries in $\{1,3\}$ through seven columns, for widths three to seven.
It permits arbitrary real missing values in the signed test and arbitrary
nonnegative reals in the other test. It checks the set of masks after
computing feasibility independently. With columns unordered and rows
labeled, the bad-mask counts were 3, 21, 85, 260 and 667 respectively.
At width seven, 58,445 of the 4,272,048 arrays admitted only signed
completions of rank at most two. The proof covers all positive real data.
[Reproduce the sweep](../examples/positive_completion.py)

A separate internal reviewer tested whether a normal with a zero coefficient
or equality in the ratio test could invalidate the claim. The argument
above includes zero coefficients, and the example with ratios $1/2$ gives
the sharp distinction at equality. The reviewer independently parameterized
normal directions and tested all 32,768 subsets of 15 pair constraints with
a normalized full column. The test found 28,672 nonnegative-completable
and 26,936 strictly positive-completable sets and agreed with both ratio
criteria on every subset. The reviewer also reproduced the seven-column
count. Historical priority and external peer review remain open.
