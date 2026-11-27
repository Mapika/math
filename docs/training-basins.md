# Fixed-scale basins for width-two diagonal matrix completion

Mark Marosi and GPT · A human–AI collaboration

Take a balanced depth-$N$ linear network with square real factors of width
two, $N\ge2$, and loss $E(W)=((W_{11}-1)^2+(W_{22}-1)^2)/2$ on its product.
The following table gives the limit for every invertible initial product $G$.
A fitted endpoint has both diagonal entries one. In the table every such
endpoint has full rank. The scale of $G$ is arbitrary.

| Initial product | Limit |
| --- | --- |
| $G$ diagonal | $\operatorname{diag}(\mathbf1_{G_{11}>0},\mathbf1_{G_{22}>0})$ |
| $G$ symmetric, nondiagonal and negative definite | Zero |
| $G$ symmetric and nondiagonal, with a positive eigenvalue | Fitted endpoint |
| $G$ nonsymmetric, $G_{12}+G_{21}=0$, and $\det G<0$ | One on the initially positive diagonal coordinate, zero elsewhere |
| All other nonsymmetric $G$ | Fitted endpoint |

Combined with the rank-one basin theorem and the stationary origin, this
classifies which initial products reach a zero-loss completion or each of
the three off-target equilibria in MAIS Problem 1(a). The table does not
specify the two missing entries at every fitted endpoint. For Gaussian
initial product the exceptional sets have probability zero, so the
fixed-scale endpoint is almost surely of full rank and zero loss.
[Rank-one theorem](rank-one-flow.md) ·
[Small-scale branch and coefficient](deep-small-initialization.md)

## Sources and scope

The 27 November 2026 check covered the original issue, the cited journal and
preprint results, and searches for equivalent zero-temperature, fixed-scale
and invariant-subspace basin statements. Chen, Kotwal and Menon already
state that the limit exists for every initialization. Treviño proves the
local attraction of fitted full-rank matrices and excludes reaching a
fitted rank-one matrix from an invertible start. His exact constructions include symmetric and equal-diagonal families.
Shin and Yun’s Proposition 4.1 gives the ordinary depth-two dynamics for
general nondegenerate initial factor rows; their Theorem 3.3 and Corollary
3.4 impose structure for the greater-depth rank law. [Shin and Yun](https://arxiv.org/html/2603.04703v1#S4.SS1) Bah
et al. study dense linear regression and almost-everywhere initialization
in the space of layer factors. Their depth-dependent rank-stratum result
does not identify these basins for partially observed products with balanced
initial factors. In particular, at the all-zero factor tuple the Hessian of
this loss vanishes at depth greater than two, since its first nonconstant
homogeneous term has degree $N$. A strict-saddle avoidance argument would
require additional information. The conclusions specific to this note are
the full-rank basin table and the elementary width-two length estimate used
to establish it. We found no earlier complete table in the sources checked.
[MAIS Problem 1(a)](https://github.com/Math-for-AI-Safety/MAIS/issues/32) ·
[Chen, Kotwal and Menon](https://arxiv.org/abs/2512.06137) ·
[Treviño, §§11.1–11.4](https://arxiv.org/html/2610.05551v1#S11) ·
[Shin and Yun](https://arxiv.org/abs/2603.04703) ·
[Bah et al.](https://arxiv.org/abs/1910.05505)

## Boundedness and possible endpoints

Write $q=2-2/N$, $s=\|W\|_{\rm op}$, $D(W)=\operatorname{diag}(W_{11},W_{22})$,
$R=I-D(W)$ and $r=\|R\|_F$. As usual,
$$
 \dot W=A_W(R),\quad A_W(H)=\sum_{j=0}^{N-1}
 (WW^T)^{(N-1-j)/N}H(W^TW)^{j/N}.
$$
Since $\dot E=-\langle R,A_W(R)\rangle_F\le0$, the two observed entries
stay bounded. For diagonal $H$ the first and last summands in its
quadratic form give at least
$$
 s^{-2/N}(W_{12}^2+W_{21}^2)\|H\|_F^2.
$$
Indeed $(WW^T)^{1-1/N}\succeq s^{-2/N}WW^T$ by spectral calculus,
with the analogous inequality on the right. The squared norms of the
$i$th row and column together include both off-diagonal entries for each
$i$. Each intermediate summand is nonnegative in the quadratic form.

Take $T=\sqrt2(\sqrt2+r(0))$. For $s\ge T$, the squared sum of the
off-diagonal entries is at least $s^2-\|D(W)\|_F^2\ge s^2/2$.
As long as $r>0$ in this region,
$$
 \|\dot W\|_F\le Ns^q r\le-2N\dot r.
$$
At $r=0$ the solution is stationary. Integrating on each excursion above
$T$ gives $\sup s\le\max(T,s(0))+2Nr(0)$. Balance implies that each
factor has norm $s^{1/N}$ by the common singular values, so the polynomial
factor equations have global solutions. On invertible products, using an
ordinary SVD in the trace derivative of the determinant gives
$$
 |(\log|\det W|)'|=|\operatorname{tr}(W^{-1}A_W(R))|
 \le 2Ns^{q-1}r.
$$
The bound prevents rank loss at finite time.

The dissipation $\langle R,A_W(R)\rangle_F$ is integrable and uniformly
continuous, since $W$ has bounded derivative and this expression is
continuous on its compact range closure. It tends to zero. At any
accumulation point, each nonzero diagonal residual must therefore have
both its corresponding row and column of $W$ zero, by the end summands
in the quadratic form. Such a residual equals one. The only remaining
possibilities besides fitted matrices are the origin and the two
one-entry diagonal equilibria $P_1=\operatorname{diag}(1,0)$ and
$P_2=\operatorname{diag}(0,1)$. Their loss values are 1 and $1/2$,
respectively. A bounded continuous trajectory has a connected
accumulation set, as the intersection of nested compact connected
closures of its tails. At a positive limiting loss the possible set
is finite, so it consists of a single point.

At limiting loss zero, choose a fitted accumulation point $W_*$. Both
its rows are nonzero. The two diagonal entries of $(W_*W_*^T)^{1-1/N}$
are positive, since a positive spectral power preserves the kernel.
Thus, for $W$ near this point and every diagonal $H$, the product operator obeys
$\langle H,A_W(H)\rangle_F\ge\kappa\|H\|_F^2$, with $\kappa>0$ uniform
in $W$. The local bounds $\dot r\le-\kappa r$ and
$\|\dot W\|_F\le C r$ trap any trajectory entering sufficiently close,
with remaining path length at most $Cr_{\rm entry}/\kappa$. Taking
entries tending to $W_*$ proves convergence there and integrability of
$r$ on the tail. The log determinant bound then proves full rank of this
endpoint, recovering the exclusion in Treviño's Proposition 11.1.

## Nonsymmetric starts

Use the signed singular coordinates of the [small-scale proof](deep-small-initialization.md#signed-singular-coordinates).
In particular $u\sin\phi=(W_{21}-W_{12})/2$, $v\sin\theta=(W_{21}+W_{12})/2$,
$c=\cos\phi$, $s>|t|$, $A\ge s^q$, and $u=(s+t)/2$, $v=(s-t)/2$.
The same coordinate formulas hold for $N=2$. A repeated singular value
would have $u=0$ or $v=0$. The first case lies in the symmetric subspace,
invariant by transposition. The second lies in the conformal plane
$W=xI+y\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$,
where $y$ stays constant and $\dot x=N(x^2+y^2)^{q/2}(1-x)$.
Smooth backward uniqueness on invertible matrices prevents a trajectory
from entering either invariant subspace from outside at finite time.
On the conformal plane with $y\ne0$, $x\to1$ directly.

Every other nonsymmetric start stays in the chart with $|c|<1$. The origin
cannot be its limit. Near a putative zero limit,
$$
 (\operatorname{arctanh}c)'=(A/u)(1-uc)\ge s^{q-1}/2,
 \qquad \dot s\ge-C s^q .
$$
If $q>1$, the latter implies a lower bound proportional to
$(1+t_{\rm time})^{-1}$ for $s^{q-1}$. If $q=1$, that power is one.
Thus $c\to1$. In the signed singular equation
$\dot s=Ns^q[(1-uc)c-v\cos^2\theta]$ the bracket becomes positive,
inconsistent with convergence of $s$ to zero.

When $G_{12}+G_{21}\ne0$, $\sin^2\theta$ is initially positive with
derivative $2A\sin^2\theta\cos^2\theta\ge0$. Each $P_i$ requires
$\sin\theta\to0$ since $v\to1/2$ there, so only a fitted endpoint
remains. When $G_{12}+G_{21}=0$, this equality persists by the same
angular equation. Such a matrix has form
$\left(\begin{smallmatrix}a&-k\\k&d\end{smallmatrix}\right)$. If its
determinant is negative, $ad+k^2<0$ forces opposite diagonal signs for
all finite time, with the initially positive coordinate fixed. A fitted
matrix in this subspace has positive determinant $1+k^2$, so the limit
must be the specified $P_i$. If its determinant is positive, $t>0$.
Near either proposed $P_i$, $u,v\to1/2$, $c\to1$ and $\cos^2\theta=1$.
The ratio $\dot t/(Nt^q)=(1-uc)c+v\cos^2\theta$ would tend to one,
contradicting $t\to0$. This proves the two nonsymmetric rows of the table.

## Symmetric and diagonal starts

Symmetry persists and inertia stays fixed at finite time. A diagonal
product evolves independently by $\dot w=N|w|^q(1-w)$ for each entry,
giving the first row of the table. A symmetric nondiagonal trajectory
cannot become diagonal at finite time by uniqueness. Write its ordered
signed eigenvalues as $\lambda>\mu$, its leading unit eigenvector as
$(\cos(\theta/2),\sin(\theta/2))$ and $v=(\lambda-\mu)/2$.
Here ordering uses the eigenvalues themselves. This chart remains valid
through equality of their absolute values. In the eigenbasis, the
off-diagonal of $R$ is $v\cos\theta\sin\theta$ and the corresponding
coefficient of $A_W$ is
$A=\sum_{j=0}^{N-1}|\lambda|^{2(N-1-j)/N}|\mu|^{2j/N}>0$.
Differentiating the eigenbasis gives $\dot\theta=A\cos\theta\sin\theta$.
Thus the initially nonzero $|\sin\theta|$ cannot tend to zero, excluding
both one-entry limits. If $W$ is negative definite, its closure is
negative semidefinite, leaving the origin. If $W$ has a positive
eigenvalue $\lambda$, the eigenvalue derivative
$\dot\lambda=N|\lambda|^q z^TRz$ for its unit eigenvector $z$ is strictly
positive near the origin. That rules out convergence to zero and forces a
fitted endpoint.

## Independent verification

Two internal reviewers challenged the estimate at large norm, possible
singular-coordinate crossings, and the basins on the two invariant
subspaces. One recovered the opposite-off-diagonal cases by multiplying
$W$ on the right by $\operatorname{diag}(1,-1)$, which gives a symmetric
flow with diagonal targets $(1,-1)$. This independently identifies the
same singleton endpoints. The same reviewer checked the signed-eigenvalue argument through ties of
the singular magnitudes and confirmed the full table at all depths
$N\ge2$. The other reviewer independently verified the generic basin,
gave a shorter path-length estimate on that set, and identified the
symmetric negative-definite exception. The proof uses smooth uniqueness
on invertible matrices at finite time and the log-determinant estimate
on any fitted tail.

An independent matrix-ODE replay tested seven exceptional families at
depths 3 and 5. At time 2500 the maximum error against the predicted
endpoints across the 14 trajectories was below $3.5\times10^{-7}$.
Separate checks used logarithms of absolute eigenvalues with fixed
signs for a negative-definite start and both determinant-negative
singleton basins. At depths 2, 3 and 5, all nine had error below
$1.19\times10^{-5}$ at time 300. Near the depth-two origin a naive
floating-point integration crossed an eigenvalue through zero and
subsequently reached the wrong equilibrium. Tracking its log magnitude
preserved the inertia that the exact dynamics maintain.
External review and historical priority remain open.
