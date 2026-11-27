# Exact nonnegative rank-two completion with an almost-complete column

Mark Marosi and GPT · A human–AI collaboration

**Theorem.** Fix an integer $k\ge0$. The input is an explicitly given finite rational partial
matrix with nonnegative observations and a distinguished column with at
most $k$ holes and at least one positive observation. All other column
supports are arbitrary. Deciding whether it has a real entrywise
nonnegative completion of rank at most two is NP-complete. NP-hardness
already holds for a complete anchor, positive observations, and only
two observations per other column. For $k=0$ every feasible input
admits a rational completion of polynomial encoding size after discarding
empty columns. Even if a sparse encoding declares exponentially many empty
columns, assigning them the all-zero column describes them succinctly.
[Earlier NP-hardness](anchored-pairs.md)

## Encoding the columns

Write $a$ for the distinguished column. Its
missing entries are the nonnegative parameters $s_1,\ldots,s_h$,
where $h\le k$. The vector $a$ is nonzero. A rank-at-most-two column
space containing $a$ is spanned by $a$ and one additional vector $b$,
allowing $b=0$ for rank one. For each other column guess one of three
cases. In the first case it equals $w_j a$ for $w_j\ge0$, so on its
observations require $w_j a_i=M_{ij}$. The sign requirement follows
from nonnegativity of the completion and the positive entry of $a$.

In the other cases write the completed column as
$(b-\ell_j a)/t_j$ and guess the sign $\epsilon_j\in\{1,-1\}$ of
$t_j\ne0$. For each observed entry require
$$ b_i-\ell_j a_i=t_j M_{ij}. $$
For every row require
$$ \epsilon_j(b_i-\ell_j a_i)\ge0,\qquad \epsilon_j t_j\ge1. $$
The lower bound of one is permissible because $b$ and every
$\ell_j,t_j$ may be scaled by the same positive scalar without
changing any completed column. A sufficiently large scalar works for
all these columns at once. Conversely, every solution gives the stated
nonnegative completion by those formulas. No step divides by an entry
of the distinguished column, so a zero at an observed or missing
position causes no exception.

After the $h$ parameters are fixed, these are linear equalities and
inequalities in the remaining variables. Split free variables into
differences of nonnegative variables and introduce slack variables to
obtain $A(s)z=d$, $z\ge0$, with polynomially many rows and columns.
Its coefficients are affine in $s$ with rational input coefficients,
and $d$ can be taken constant. Empty columns can be discarded, so the
number of row-column pairs used in this explicit description is polynomial
in the ordinary sparse encoding as well.

## A polynomial certificate for fixed $k$

If the system is feasible at some $s$, choose a feasible nonnegative
$z$ with inclusion-minimal support $J$. Its columns in $A(s)$ are
linearly independent. Otherwise a dependence supported on $J$ can be
oriented to have a positive coordinate, and subtracted until the first
positive entry of $z$ reaches zero while maintaining nonnegativity.
Guess $J$ and an equally large row set $I$ forming an invertible
minor. Let $D(s)=\det A_{I,J}$ and let $D_j(s)$ be the determinants
obtained by replacing column $j$ with $d_I$. Now it suffices to test
the existence of $s\ge0$ with
$$
 D(s)^2>0,\qquad D(s)D_j(s)\ge0\ (j\in J),\qquad
 \sum_{j\in J} A_{ij}(s)D_j(s)=d_i D(s)\quad(\text{all }i).
$$
Indeed the standard-form variables on $J$ are $D_j/D$ and all others
are zero. For empty support use $D=1$ and the same equation. The
guess has polynomial size. If the minor size is $q$, each determinant
has total degree at most $q$. For fixed $k$ it has at most
$\binom{q+k}{k}$ coefficients. After clearing input denominators the
coefficient bit lengths are polynomial by the determinant expansion.
The dense coefficients can be computed in polynomial time for fixed $k$,
for example by evaluating exact determinants on a rectangular integer
grid with $q+1$ points per coordinate and interpolating. The same bounds
hold for the displayed sign and equality tests with their updated
degrees. Fixed-dimensional real algebraic decision is polynomial in
the number of predicates, degrees, and coefficient bit lengths. This
gives a deterministic polynomial verifier for the discrete guess at each
fixed $k$. For $k=0$ the determinants give a rational feasible vector
of polynomial bit length, and the column formulas preserve that bound.
Eliminating the linear variables from a system with parameter-dependent
coefficients by selecting determinant minors has prior algorithmic
precedents, including Baumann et al. §4.1 for singly nonlinear systems.
Here the matrix-specific step is expressing all unrestricted column
supports with just the anchor's missing entries as nonlinear parameters.
[Baumann et al., §4.1](https://doi.org/10.4230/LIPIcs.ICALP.2024.126) ·
[Renegar's decision theorem](https://doi.org/10.1016/S0747-7171(10)80003-3)

## Prior work and verification

Kubjas and Metsälampi give a geometric criterion for nonnegative
rank completion and a theorem for a partial matrix with a single
missing entry in the entire matrix. Here the bound applies to one
distinguished column, and the rest of the matrix may be arbitrarily
sparse. The search on 27 November 2026 covered almost-complete columns,
parametric linear feasibility and rational witnesses for rank-two
completion. With even one hole in the distinguished column, positive
observations can force a unique completion of unbounded algebraic
degree. [Kubjas and Metsälampi](https://doi.org/10.1016/j.laa.2026.04.032) ·
[Binary high-degree construction](binary-completion-degree.md)

An independent internal reviewer tested the possibility that a missing
anchor entry equals zero, the common normalization of the inverse slopes,
the existence of a support-minimal linear solution, and the complexity
of generating the determinant predicates in fixed dimension. The linear
model uses no reciprocal of an anchor entry, and all nonproportional
columns share the same freely scalable vector. The reviewer also noted
that a sparse input can declare exponentially many empty columns. Recording
one default zero column for those indices gives the stated succinct
rational witness when the anchor is complete.

The replay tests the reciprocal-slope model against a separate solver
encoding the vanishing of all ordinary three-by-three minors and the
entrywise inequalities. The two tests agree on 75 instances with
rational data, including zero anchor entries. Of those, 51 admit a
completion and 24 do not. External peer review and historical priority
remain open. [Exact decision replay](../examples/almost_complete_column.py)
