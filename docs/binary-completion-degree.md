# Two observation values force a unique completion of arbitrarily high degree

Mark Marosi and GPT · A human–AI collaboration

**Theorem.** For every even $n\ge4$ there is an $(n+1)\times(n+1)$
partial matrix observed only at values 1 and 2 whose unique real
completion of rank at most two is strictly positive. The missing
entry where its border row and column meet has algebraic degree
exactly $n-1$ over the rationals. Every completed entry belongs to
that same number field. All other entries of the border row and column
are observed.

The construction gives a family without rational witnesses among the
yes-instances of the almost-complete-column decision problem.
[Companion complexity result](almost-complete-column.md)

## The binary observations and the missing corner

For each even $n\ge4$ take rows and columns $0,1,\ldots,n$.
The border row has observations $M_{0j}=1$ for $j>0$. The border
column has $M_{i0}=1$ for $1\le i<n$ and $M_{n0}=2$, and its corner
is missing. In the interior observe the diagonal entries and the successor
of each row, with the successor of $n$ interpreted as column one.
For $1\le i<n$ these two observations are respectively 1 and 2.
For row $n$ they are 2 and 1. These are all observations. Divide the
last row by two, a rational invertible positive scaling. The two borders
are now all ones off the corner, every observed interior diagonal is
one, and the cyclic successors are two apart from the last, which is
one half.

Write $c$ for the missing corner. If $c=0$, the nonborder rows have
identical first entries one. Their differences must be multiples of
the border row in any rank-at-most-two completion, since the nonzero
border row spans the kernel of projection to the first coordinate in
its two-dimensional row space. Thus the interior has the form
$u_i+v_j$ and its sums on the two observed perfect matchings agree.
They are instead $n$ and $2(n-1)+1/2$. Hence $c\ne0$.

## The real root and its field degree

Set $x=1/c$. By the Schur complement, the interior matrix minus $x$
in every position must have rank at most one. Multiplying the observed
residuals on the two matchings gives the necessary equation
$$
 (1-x)^n=(2-x)^{n-1}(1/2-x).
$$
The value $x=2$ is impossible in this equation. Put
$y=(1-x)/(2-x)$, which cannot equal one. Dividing and factoring gives
$$ y^n=\tfrac32 y-\tfrac12,\qquad 2(y+y^2+\cdots+y^{n-1})=1. $$
For even $n$, the sum on the left before multiplication by two is
negative for $y<0$, since it is $y(1-y^{n-1})/(1-y)$. It increases
strictly on the positive half-line. At $y=1/3$ the finite sum is
less than $1/2$, and at $y=1/2$ it exceeds $1/2$. Thus there is exactly
one real solution, with $0<x<1/2$. All residual observations are
strictly positive. Factoring around the connected even cycle from one
fixed row scale gives all remaining row and column factors uniquely up
to reciprocal scaling. The cycle equation ensures that the final edge
matches. Thus the unique rank-one residual completion is positive.
Adding $x$ entrywise and restoring the borders and last-row scaling
gives the unique real rank-at-most-two completion, which has rank two
because the Schur complement is nonzero.

For $z=1/y$ the equation is the monic polynomial
$$ z^{n-1}-2(z^{n-2}+\cdots+z+1)=0. $$
It is Eisenstein at two. Both $c$ and $z$ are rational fractional
linear functions of each other, with nonvanishing denominators at the
solution. The missing corner has degree exactly $n-1$, and all entries
belong to the same field by the rational cycle construction. Hence the
entire unique completion has field degree exactly $n-1$ despite using
only observed integers one and two.

## Prior work and verification

On 24 October
2026 Alper Ferudun publicly gave the Schur-complement cycle equation and
proved that a generic cycle of length $2n$ with its border intersection
missing has $n-1$ complex rank-two completions. Bernstein, Blekherman
and Sinn had analyzed quadratic ambiguity on the four-by-four missing-
diagonal example. The construction above specializes the earlier cycle polynomial to binary
observations and controls every real root. The search covered border-cycle circuit polynomials, binary
rational inputs and explicit algebraic-degree witnesses.
[Ferudun, October 2026](https://eulersolve.org/papers/owr-13346-003/) ·
[Bernstein, Blekherman and Sinn](https://arxiv.org/abs/1802.09513) ·
[Király, Theran and Tomioka](https://jmlr.org/papers/v16/kiraly15a.html)

The strongest objection was that clearing the
corner denominator can introduce a spurious solution with corner zero.
The two unequal observed matching sums exclude that solution before the
Schur reduction. The reviewer independently used exact Sturm counts and
irreducibility tests for each even cycle parameter from 4 through 22.

The replay verifies every observed entry by exact quotient-field
arithmetic, checks irreducibility and isolates the sole real root for
degrees 3, 5, 7, 11 and 19. The proof covers all even $n\ge4$.
This is an independent internal review. External peer review and
historical priority remain open. [Exact algebraic replay](../examples/almost_complete_column.py)
