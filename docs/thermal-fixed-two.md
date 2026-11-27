# The full fixed-temperature flow at width and depth two

Mark Marosi and GPT · A human–AI collaboration

Let $\beta>0$ be fixed and put $k=1/\beta$. Use the free energy
$E-\beta^{-1} S_2$ for diagonal completion with unit observations,
and the sum convention for the balanced product mobility. Write
$$
 W=\begin{pmatrix}x+y&p-w\\p+w&x-y\end{pmatrix},\quad
 d=\det W=x^2+w^2-y^2-p^2,\quad
 \ell=\|W\|_* .
$$
Here $\|W\|_*$ is the sum of the two singular values and
$E=(x-1)^2+y^2$. All results below concern physical time $t\to\infty$
at this fixed temperature. Attach a subscript $0$ to initial quantities.
The bounded basins at depth two have also been classified for every width
$d\ge3$. [Higher-width basin classification](thermal-bounded-basins.md)

**Classification.** Every invertible initial product exists and stays
invertible at all finite positive times. Its norm tends to infinity
exactly in the following cases:

| Determinant | Escape condition | Bounded alternative |
| --- | --- | --- |
| $d_0>0$ | $w_0\ne0$ | Full-rank critical limit |
| $d_0<0$ | $p_0\ne0$ | Full-rank critical limit for $k>4$, rank-one boundary limit for $0<k\le4$ |

Thus almost every invertible initial product escapes. For every escaping
trajectory, with no genericity qualification beyond the table,
$$
 \frac{\ell(t)}{t}\longrightarrow k,\qquad
 \ell(t)^2(x(t)-1)\longrightarrow k,\qquad
 E(W(t))\sim\frac{k^2}{\ell(t)^4}.
 \tag{1}
$$
The unequal-diagonal coordinate $y$ decays exponentially. The entire
matrix has the following limit:
$$
 \frac{W(t)}{t}\longrightarrow
 \frac{k}{2}\begin{pmatrix}0&a-b\\a+b&0\end{pmatrix},
 \quad (a,b)=
 \begin{cases}
 (p_0/\sqrt{p_0^2+d_0},\,\operatorname{sgn}w_0),&d_0>0,\\
 (\operatorname{sgn}p_0,\,w_0/\sqrt{w_0^2+|d_0|}),&d_0<0.
 \end{cases}                                                    \tag{2}
$$
The two off-diagonal coefficients in (2) are nonzero, so both singular
values grow linearly. Dividing the displayed limiting matrix by its
Frobenius norm gives the direction in Frobenius normalization.

## Matrix identities

Put $L=(WW^T)^{1/2}$, $R=(W^TW)^{1/2}$ and
$B=\operatorname{diag}(1-x-y,1-x+y)$. On $\mathrm{GL}_2$ the balanced
mobility is $H\mapsto LH+HR$. Here $S_2=\tfrac12\log\ell$ up to a
constant. At a singular value decomposition the two Euclidean singular
derivatives of entropy are both $1/(2\ell)$, and the mobility multiplies
the diagonal singular directions by twice their singular values.
Consequently the full equation is
$$
 \dot W=LB+BR+\frac{k}{\ell}W .                                \tag{3}
$$
Additionally
$$
 \ell=2\max(\sqrt{x^2+w^2},\sqrt{y^2+p^2}),\qquad
 L=(WW^T+|d|I)/\ell,\quad R=(W^TW+|d|I)/\ell .
$$
These identities follow from $\ell^2=\|W\|_F^2+2|d|$ and
Cayley–Hamilton. They include repeated positive singular values.
[Menon and Yu](https://arxiv.org/abs/2509.09088) ·
[Treviño, metric and entropy conventions](https://arxiv.org/html/2610.05551v1#S2)

Entrywise expansion of (3) gives
$$
 \begin{aligned}
 \dot x&=\ell(1-x)+(k-4y^2)x/\ell,\\
 \dot y&=\big[(k+4x(1-x))/\ell-\ell\big]y,\\
 \dot p&=(k+4x(1-x))p/\ell,\qquad
 \dot w=(k-4y^2)w/\ell .
 \end{aligned}                                                  \tag{4}
$$
For example $L_{12}=(2xp+2yw)/\ell$, $R_{12}=(2xp-2yw)/\ell$,
and the differences of the diagonal entries of $L,R$ are respectively
$4(xy-pw)/\ell$ and $4(xy+pw)/\ell$. Let $Q=WR^{-1}$ be the orthogonal
polar factor. Since $\nabla\ell=Q$ and $Q^TL=RQ^T=W^T$, tracing (3)
against $Q$ gives
$$
 \dot\ell=k+2\langle W,B\rangle_F=k+4x(1-x)-4y^2\le k+1 .       \tag{5}
$$
Jacobi's formula gives
$d(\log|d|)/dt=2\langle Q,B\rangle_F+2k/\ell$.
On $d>0$ the polar factor is
$2\left(\begin{smallmatrix}x&-w\\w&x\end{smallmatrix}\right)/\ell$;
on $d<0$ it is
$2\left(\begin{smallmatrix}y&p\\p&-y\end{smallmatrix}\right)/\ell$.
One can check these formulas by multiplying by $R$. It follows that
$$
 \frac{d}{dt}\log\sqrt{|d|}
 =\begin{cases}
 (k+4x(1-x))/\ell,&d>0,\\
 (k-4y^2)/\ell,&d<0.
 \end{cases}                                                    \tag{6}
$$

For completeness, free-energy descent and $E\ge0$ give
$\ell\ge c:=\ell_0\exp(-2E(W_0)/k)>0$ along any local solution.
Equation (5) gives $\ell(t)\le\ell_0+(k+1)t$. Thus on every finite
interval the product and all diagonal residuals are bounded, and the
Jacobi formula bounds $|d(\log|d|)/dt|$. The solution stays in a compact
subset of $\mathrm{GL}_2$ on bounded time intervals. Smooth ODE continuation
proves global existence.

## The escaping cases

For $d>0$, (4) and (6) give constants $p/\sqrt d=p_0/\sqrt{d_0}$ and
$$
 y/\sqrt d=(y_0/\sqrt{d_0})\exp\big(-\textstyle\int_0^t\ell\big).
$$
For $d<0$ and $p_0\ne0$, $w/\sqrt{|d|}=w_0/\sqrt{|d_0|}$ and
$y/p=(y_0/p_0)\exp(-\int_0^t\ell)$. Since $\sqrt{|d|}\le\ell/2$ and
$|p|\le\ell/2$, in both cases
$|y|\le C(1+t)e^{-ct}$ with $c>0$. In particular $k-4y^2\ge k/2$
eventually. The integral $\int^\infty dt/\ell$ diverges by (5).
On $d>0$ with $w_0\ne0$, (4) implies $|w|\to\infty$.
On $d<0$ with $p_0\ne0$, (6) implies $\sqrt{|d|}\to\infty$, including
the case $w_0=0$. Thus $\ell\to\infty$ in each escaping case.

From (4), $x-1$ solves $\dot z=-A z+f$ with
$A=\ell-(k-4y^2)/\ell$ and $f=(k-4y^2)/\ell$. Eventually $A\ge1$
and $f/A\to0$, so $x\to1$. We use here the scalar comparison fact that
if $A>0$, $\int^\infty A=\infty$, and $f/A\to b$, then the solution
of $\dot z=-A z+f$ tends to $b$. Variation of constants averages $f/A$
against weights whose integral tends to one and whose mass on every
fixed initial interval tends to zero. Now (5) gives $\dot\ell\to k$.
For $Z=\ell^2(x-1)$ the same scalar equation has coefficient
$A-2\dot\ell/\ell$ and forcing $(k-4y^2)\ell$. The coefficient tends
to infinity and the forcing-to-coefficient ratio tends to $k$. This
proves (1), since $y$ decays exponentially and $\ell=O(1+t)$.

On $d>0$, $\ell^2/4=x^2+w^2=y^2+p^2+d$. The invariant $p/\sqrt d$
determines the limit of $2p/\ell$, and $2w/\ell\to\operatorname{sgn}w_0$
because $x\to1$. On $d<0$, $\ell^2/4=y^2+p^2=x^2+w^2+|d|$.
The invariant $w/\sqrt{|d|}$ and $y\to0$ likewise give (2).

## The bounded cases

On $d>0,w_0=0$ the matrix stays symmetric, $\ell=2|x|$ and the sign
$\sigma=\operatorname{sgn}x_0$ stays fixed. The proof of exponential
decay for $y$ given above applies here as well. By (5),
$\dot\ell=k+2\sigma\ell-\ell^2-4y^2$. This bounds $\ell$ from above.
Since $\ell\ge c>0$, scalar comparison with the limiting quadratic
gives $\ell\to\sigma+\sqrt{1+k}$: for every sufficiently small
neighborhood of this positive root the derivative points uniformly
toward it outside the neighborhood for all sufficiently large times
on the bounded range below and above it. Therefore
$x\to(1+\sigma\sqrt{1+k})/2$, $y,w\to0$,
and $p/|x|\to p_0/\sqrt{p_0^2+d_0}$.
The latter ratio has magnitude less than one, giving a full-rank limit.
Continuity of the autonomous field makes every convergent full-rank
limit a critical point.

It remains to treat $d<0,p_0=0$. Here $p=0$ and $\ell=2|y|$.
Set $A=|y|+x$, $B_-=|y|-x$, both strictly positive since
$y^2=x^2+w^2+|d|$. Their sum is $\ell$, and (4) gives
$$
 \dot A=A\left[2(1-A)+\frac{k}{A+B_-}\right],\qquad
 \dot B_-=B_-\left[-2(1+B_-)+\frac{k}{A+B_-}\right].
$$
Equivalently $\dot u_i=-2u_i\partial_i\Phi(u)$, with
$$
 u=(A,B_-),\qquad
 \Phi(A,B_-)=\tfrac12(A-1)^2+\tfrac12(B_-+1)^2
               -\tfrac k2\log(A+B_-).
$$
The function is strongly convex with Hessian at least $I$. Its
minimizer in the nonnegative quadrant away from the origin is
$$
 (A_*,B_*)=
 \begin{cases}
 (1+\sqrt{k}/2,\,-1+\sqrt{k}/2),&k>4,\\
 ((1+\sqrt{1+2k})/2,\,0),&0<k\le4 .
 \end{cases}
$$
These values follow from the interior first derivatives or, at $B_*=0$,
from $\partial_A\Phi=0$, $\partial_{B_-}\Phi\ge0$. To show convergence,
use $\sum_i(u_i-u_i^*-u_i^*\log(u_i/u_i^*))$ with summand $u_i$
when $u_i^*=0$. Its derivative is
$-2\langle u-u^*,\nabla\Phi(u)\rangle\le-2|u-u^*|^2$ by strong
convexity and constrained optimality. Its nonnegative sublevel bounds
$u$ above. Since $\ell\ge c$, the displayed evolution bounds $\dot u$,
so integrability and uniform continuity of $|u-u^*|^2$ imply $u\to u^*$.
Finally $x=(A-B_-)/2$, $y=\operatorname{sgn}(y_0)(A+B_-)/2$ and
$w/\sqrt{AB_-}=w_0/\sqrt{w_0^2+|d_0|}$ by (6) and (4).
This last ratio has magnitude less than one. For $k>4$ the limit is full
rank and critical; for $k\le4$ it is a diagonal rank-one matrix with
single positive entry $A_*$. This proves the alternative in the table
at the transition as well.

## Prior work and scope

On 27 November 2026 we checked the open MAIS proposal, all-state
upstream submissions and literature on finite-temperature depth-two
completion. Treviño's generic unboundedness theorem assumes $N>2$.
Sections 12.4–12.5 ask for true divergence, loss decay and limiting
direction and describe depth two as exceptional. Chen, Kotwal and
Menon study energies that depend symmetrically on singular values.
The scaled-rotation family already gives one explicit escape profile.
The present statement treats all invertible initial products at exactly
width two, depth two. The [low-temperature fitted flow](thermal-depth-two.md)
concerns a different order of limits. Historical priority and external
review remain unverified. [MAIS Problem 1(c)](https://github.com/Math-for-AI-Safety/MAIS/issues/32) ·
[Treviño, §§12.4–12.5](https://arxiv.org/html/2610.05551v1#S12.SS4) ·
[Chen, Kotwal and Menon](https://arxiv.org/abs/2512.06137) ·
[Scaled rotations](thermal-scaled-rotations.md)

The [numerical check](../examples/thermal_fixed_two.py) compares (4) to an independent
dense singular-value implementation of the complete matrix field at
1,000 random invertible matrices. It integrates three escaping matrices
to $t=600$. The normalized losses $E\ell^4/k^2$ were all within $0.000022$
of one. Five bounded examples cover both definite signs and the three
temperature regimes of the exceptional negative-determinant case.
Near a rank-one endpoint, a direct determinant comparison can change
sign through roundoff. The check compares the early bounded trajectories
to the dense flow, then integrates on their invariant sets; on $p=0,d<0$
it uses $\log A,\log B_-$. At $k=4$ the coordinate error was $0.00246$
at $t=10{,}000$. These are floating-point checks.

An independent internal reviewer challenged the transition $k=4$ on
the negative-determinant exceptional plane. The determinant can vanish
at infinite time, so an argument using only interior critical points
would miss its limit. The quadrant Lyapunov function allows a zero
minimizing component and gives $B_-\to0$ also at equality. The reviewer
also checked both definite signs on the symmetric plane, determinant
preservation at every finite time, the signs in (2), and the scalar
tracking estimate that yields the first correction to the diagonal.
