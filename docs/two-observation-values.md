# Two positive observation values suffice at row degree four

Mark Marosi and GPT · A human–AI collaboration

Let $r=(1+\sqrt5)/2$. Deciding whether a finite partial matrix with
entries in the fixed alphabet $\{1,r\}$ can be completed to a
nonnegative real matrix of rank at most two is NP-hard, even when each
row has at most four observations, each column has at most three, and
every input in the reduction has a signed rank-two completion. The
observed entries can be encoded by a single bit each, since $r$ is one
fixed real algebraic number for the entire decision problem.
The yes-completions have forced zero entries. This result gives no
hardness assertion for two *rational* positive symbols at these degree
bounds, or for approximate fitting.

## A block with two symbols

Use the identity $r^2=r+1$ and put
$$
 B(x)=\begin{pmatrix}1&r&r\\r&r&1\\r&1&x\end{pmatrix}.
$$
Its northwest minor is $r-r^2=-1$. Its determinant at $x=0$ is
$2r^2-r^3-1=0$. Thus $x=0$ in every signed
completion of rank at most two. A nonnegative factorization is
$$
 \begin{pmatrix}0&r\\1/r&1\\1&0\end{pmatrix}
 \begin{pmatrix}r&1&0\\1/r&1&1\end{pmatrix}=B(0).
$$
In any nonnegative factorization, the last row factor and last column
factor are nonzero, because each has positive observations. Their
inner product vanishes, so they lie on opposite coordinate axes.
The displayed factors allow either axis for the exposed row and
arbitrary independent positive magnitudes $u,v$ for the exposed row
and column. Multiply the row-factor matrix by $\operatorname{diag}(u,1/v)$,
multiply the column-factor matrix on the left by its inverse, and
interchange axes if needed.

Start from the known NP-hard problem of bicoloring a 3-uniform,
4-regular hypergraph with no monochromatic edge. Use the previous
degree-four reduction with $B$ for each node of its binary trees.
One tree per vertex has depth two, with its four leaves assigned to
its occurrences. A tree edge observes value one on its parent row and
child column. Hence adjacent blocks have opposite row axes and every
leaf has its root's axis. For every hyperedge, cyclically connect its
three distinct occurrence rows by three new pair columns. Each
observes 1 at its tail and $r$ at its head.
[Darmann, Döcker and Dorn](https://arxiv.org/abs/2412.03395) ·
[Three-symbol reduction and signed construction](four-observations-per-row.md)

A monochromatic hyperedge would require three successive multiplications
by $r$ around its row-magnitude cycle, which is impossible since $r>1$.
For a bicoloring, each cycle has one same-color pair. Give its tail row
magnitude 1 and its head row magnitude $r$. Give the other leaf and
every nonleaf row magnitude 1. Each occurrence belongs to one hyperedge.
Use the reciprocal of the parent row magnitude for every nonroot
exposed column and 1 at the root. Every mixed-color pair can then
fit its observations independently in the two coordinates. The
same-color pair needs value one in its active coordinate. Assembling
the factors gives a nonnegative completion. Conversely every
nonnegative rank-at-most-two completion admits a nonnegative two-factor
representation and hence a bicoloring. [Rank-two factorization equivalence](https://doi.org/10.1016/j.laa.2026.04.032)

For an unrestricted signed fit choose exposed row $(1,t_i)$ at block
$i$ with all $t_i$ distinct integers. Its exposed column is a nonzero
multiple of $(-t_i,1)^T$, scaled to give one on the parent row. This
can always be done. Independent changes of basis in each prototype
realize the prescribed row and column simultaneously, as in the
three-symbol proof. Two distinct cycle rows can fit any pair of
values, including $(1,r)$. The signed factors lie in $\mathbb Q(\sqrt5)$.
Each exposed row is used twice beyond the two local observations, and
each exposed column is used at most once beyond its two. The other
rows and columns have degree three. The empty hypergraph maps to
one copy of $B$, which has rank exactly two.

## The only ratio for a single three-by-three block

Suppose the eight observations in a three-by-three block with one
missing corner come from any two positive values. Divide all entries
by the smaller value, giving alphabet $\{1,t\}$ with $t>1$. The
following result concerns a corner forced to *zero* in every signed
rank-at-most-two completion of that block and assumes a signed
completion exists. Then necessarily $t=r$. This also applies if
positive row and column scalings were used to express a different
block in a two-value alphabet, since such scalings preserve rank
and a zero in the missing corner.

Write the matrix as
$$
 \begin{pmatrix}t^a&t^b&t^e\\t^c&t^d&t^f\\t^g&t^h&x\end{pmatrix},
 \qquad a,b,c,d,e,f,g,h\in\{0,1\}.
$$
The northwest minor must be nonzero. With zero coefficient of $x$
the determinant is constant, and signed feasibility would then allow
every $x$. Thus $a+d\ne b+c$. The determinant at $x=0$ vanishes
exactly when
$$
 t^{g+d+e}+t^{h+a+f}=t^{g+b+f}+t^{h+c+e}.
$$
Subtract the right side from the left to form $P(t)$. Since
$P'(1)=a+d-b-c\ne0$, the two exponent multisets differ.
Each side is a sum of two powers with exponents in $\{0,1,2,3\}$.
After sorting both pairs, a coordinatewise strict advantage in at
least one exponent makes equality impossible. For the remaining pairs one has both the smaller minimum and the
larger maximum. Up to interchanging
the two sides, the possibilities are
$$
 (0,2):(1,1),\quad (0,3):(1,1),\quad (0,3):(1,2),
 \quad (1,3):(2,2),\quad (0,3):(2,2).
$$
For the first four, subtraction gives respectively $(t-1)^2$,
$(t-1)(t^2+t-1)$, $(t-1)(t^2-1)$ and $t(t-1)^2$, all positive.
For the last it gives $(t-1)(t^2-t-1)$. Its only root greater
than one is $r$. The explicit block attains that ratio.

## Prior work and scope

The check on 27 November 2026 covered nonnegative rank-two completion
with two positive symbols, forced missing zeros, fixed low observation
degrees, and public submissions on matrix completion. Kubjas and
Metsälampi give a general geometric completion criterion and results
on three-by-three masks and single missing entries. The existing
three-symbol construction supplies the reduction architecture. The
change here is the binary algebraic alphabet and the necessary and
sufficient ratio for this one-block zero mechanism. No prior theorem
with these hypotheses was located, and historical priority remains
unverified. [Kubjas and Metsälampi](https://doi.org/10.1016/j.laa.2026.04.032) ·
[Authors' computation repository](https://github.com/kaiekubjas/geometry-of-low-nonnegative-rank-matrix-completion)

## Independent review and verification

A separate internal reviewer checked the prototype factorization, the
independence of the two port magnitudes, the signed change of basis,
and the three-cycle contradiction. The strongest objection to the
ratio classification was that a zero northwest minor could bypass
the list of exponent comparisons. With that minor zero, signed feasibility
leaves every corner value possible, eliminating this case. The reviewer
also independently enumerated all 256 assignments and verified all five
polynomial factorizations. Exactly four assignments with an invertible
pivot force the corner to zero at the golden ratio.

The replay constructs signed and nonnegative witnesses over the
quadratic number field on the 15-vertex bicolorable instance from
the three-symbol reduction. It fits all 1,050 observations exactly.
On the 21-vertex instance containing a Fano plane it reproduces all
1,470 observations in a signed fit. The nonnegative impossibility of
the latter follows from the proved reduction and the Fano obstruction.
[Exact binary replay](../examples/two_observation_values.py)
