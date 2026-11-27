# Small full-rank starts for diagonal completion at depth greater than two

Mark Marosi and GPT · A human–AI collaboration

Fix an integer depth $N>2$. The observed entries of a two-by-two real product
matrix $W$ are its two diagonal entries, both with target one. Consider ordinary
Euclidean gradient flow on balanced square factors, equivalently the reduced
product flow used in MAIS Problem 1. Write $p=1-2/N$ and $q=1+p$.
A generic start below means a real $G$ with
$$
 \det G\ne0,\qquad G_{21}-G_{12}\ne0,\qquad G_{21}+G_{12}\ne0.
$$

**Theorem.** For every such $G$, all sufficiently small scales
$\varepsilon>0$ give a full-rank zero-loss limit $W_\infty(\varepsilon G)$.
Set $e=\operatorname{sgn}(G_{12}+G_{21})$ and let $a>b>0$ be the
singular values of $G$. Then
$$
 W_\infty(\varepsilon G)\longrightarrow
 J_e=\begin{pmatrix}1&e\\e&1\end{pmatrix},\qquad
 \frac{\sigma_2(W_\infty(\varepsilon G))}{\varepsilon}
 \longrightarrow (b^{-p}-\operatorname{sgn}(\det G)a^{-p})^{-1/p}.
$$
Training time tends to infinity at fixed scale first. The threshold for
the scale may depend on $G$. For a matrix of four independent standard
Gaussian entries the three genericity conditions hold almost surely.
Conjugation by $\operatorname{diag}(1,-1)$ preserves its law and determinant
and reverses $e$. Thus the pathwise small-scale limit, conditional on either
determinant sign, has mass $1/2$ at each of $J_{+1}$ and $J_{-1}$, and the
smaller singular value has exponent one. The probability statement concerns the law of the almost-sure pathwise
double limit. The proof here establishes endpoint existence at every
sufficiently small scale for each generic $G$. The separate fixed-scale
result shows that an endpoint exists for every start and gives the full-rank
basin at any scale. The endpoint is measurable as the pointwise limit of
finite-time balanced flows from a measurable SVD lift.
[Fixed-scale classification](training-basins.md)

## Prior work

On 27 November 2026 we checked the MAIS issue and discussion, Treviño's
zero-temperature analysis, Shin and Yun's matrix-completion results, public proof submissions,
and literature on
small-initialization spectral alignment and greedy low-rank learning.
The MAIS issue predicts the two conditional laws and exponent numerically.
Treviño's Proposition 11.4 supplies the angular equations for positive
determinant. Theorem 11.7 **already proves** the small-scale law at positive
determinant on the equal-diagonal family with positive initial trace,
including the linear smaller singular value and the asymmetry exponent.
His Proposition 11.5 includes symmetric examples of both determinant signs.
Shin and Yun treat structured starts under block-diagonal observations.
The argument below adapts the singular coordinates, controls the
unequal-diagonal term during escape from the origin, and transfers the
trajectory through a symmetric rank-one start. We found no earlier solution
of the stated Gaussian problem. External review and priority remain open.
[MAIS Problem 1(b)](https://github.com/Math-for-AI-Safety/MAIS/issues/32) ·
[Treviño, §§11–12](https://arxiv.org/html/2610.05551v1#S11) ·
[Shin and Yun](https://arxiv.org/abs/2603.04703) ·
[Greedy low-rank learning](https://arxiv.org/abs/2012.09839)

## Signed singular coordinates

Let $D(W)=\operatorname{diag}(W_{11},W_{22})$, $R=I-D(W)$ and
$$
 A_W(H)=\sum_{j=0}^{N-1}(WW^T)^{(N-1-j)/N}H(W^TW)^{j/N}.
$$
The flow is $\dot W=A_W(R)$. In a signed singular-value frame
$W=U\operatorname{diag}(s,t)V^T$ with $s>|t|>0$, both frames can be
chosen as rotations. Put $u=(s+t)/2$, $v=(s-t)/2$ and write
$$
 W=\begin{pmatrix}u\cos\phi+v\cos\theta&
          v\sin\theta-u\sin\phi\\
          v\sin\theta+u\sin\phi&u\cos\phi-v\cos\theta\end{pmatrix}.
$$
Here $U$ and $V$ have angles $(\theta+\phi)/2$ and $(\theta-\phi)/2$.
Both $u,v$ are positive. Define
$A=\sum_{j=0}^{N-1}s^{2(N-1-j)/N}|t|^{2j/N}$ and $c=\cos\phi$.
In particular $s^q\le A\le Ns^q$. The four equations are
$$
\begin{aligned}
 \dot s&=Ns^q[(1-uc)c-v\cos^2\theta],&
 \dot t&=N|t|^q[(1-uc)c+v\cos^2\theta],\\
 \dot\theta&=A\sin\theta\cos\theta,&
 \dot c&=(A/u)(1-uc)(1-c^2).
\end{aligned}
$$
To derive them for either sign of $t$, the diagonal coefficients of
$A_W$ in the singular frame are $Ns^q,N|t|^q$ and both off-diagonal
coefficients are $A$. The squared metric for coordinate changes is
$ds^2/(Ns^q)+dt^2/(N|t|^q)+2v^2d\theta^2/A+2u^2d\phi^2/A$.
Taking the negative gradient of $(1-uc)^2+v^2\cos^2\theta$ yields
the equations. A quantity that measures separation is
$$
 B=\operatorname{sgn}(t)|t|^{-p}-s^{-p},\qquad
 \dot B=-2(N-2)v\cos^2\theta .
$$

## Leaving the origin

Set $W=\varepsilon X$ and $\tau=\varepsilon^p t_{\rm time}$. The
rescaled equation is $X'=A_X(I-\varepsilon D(X))$, starting at $G$.
On any compact full-rank segment of the limiting **trace flow**
$X'=A_X(I)$, ordinary smooth dependence gives convergence of these
trajectories as $\varepsilon\to0$. In this limiting flow $\theta$ and
$B=B_0=\operatorname{sgn}(\det G)b^{-p}-a^{-p}$ are constant,
$s'=Ns^q c$, and $c'=(A/u)(1-c^2)$.

Starting at the stipulated $G$, the trace flow reaches arbitrarily large
$s$ with $c$ arbitrarily close to one and $|t|$ bounded. Here are the
details for an initially negative trace as well. On any bounded
finite-time segment the singular-value inequalities
$|\dot\sigma_i|\le N\sigma_i^q$ prevent rank loss. For positive
determinant, $B_0>0$ prevents $s=t$. For negative determinant, $s=-t$
would make $u=0$, so $X$ would be symmetric. The trace flow is smooth
on invertible matrices and invariant under transposition. Backward
uniqueness excludes entry into its symmetric subspace from a nonsymmetric
start. Thus the chart persists while $s$ stays bounded at finite time.
Initially $|c|<1$ by nonsymmetry. The derivative of $\operatorname{arctanh}c$
is $A/u\ge s^p$. If $s$ stays bounded for all positive time, comparison
with $s'\ge-Ns^{1+p}$ gives $s^p\ge(a^{-p}+Np\tau)^{-1}$, whose integral
diverges. Then $c\to1$ and $s'\ge Ns^{1+p}/2$ eventually contradicts
boundedness. In the unbounded case $c$ becomes positive, $s$ then
increases, and $s'\le Ns^{1+p}$ implies $\int s^p d\tau\ge
\int ds/(Ns)=\infty$ as $s\to\infty$. Therefore $c\to1$.
The constant $B_0\ne0$ gives $|t|\to|B_0|^{-1/p}$.

Choose a large fixed $L$ on this trace trajectory with $s=L$, $c>3/4$
and $2(L/2)^{-p}<|B_0|/4$. Fix the corresponding rescaled time.
Returning to the physical flow there gives
$s_0/\varepsilon\to L$, $c_0>2/3$ for small scales, and
$\theta_0\to\theta_G$ in a local angle chart. Also
$B=\varepsilon^{-p}B_0+O_G(\varepsilon^{1-p})$ there because over the fixed
rescaled-time segment the physical $v=O_G(\varepsilon)$ and the elapsed
physical time is $O_G(\varepsilon^{-p})$.

Choose a small fixed exit size $\rho<1/12$. Until $s=\rho$, the
bounds $u,v\le s$ give $1-uc>0$, so $c\ge2/3$ and
$\dot s\ge Ns^q/3$ throughout the chart. Hence
$$
 |B(s)-B(s_0)|\le C_N\int_{s_0}^s z^{1-q}dz\le C_N\rho^{2-q}.
$$
For positive determinant $B$ stays positive and comparable to
$\varepsilon^{-p}$, so $t=O_G(\varepsilon)$ and a collision $s=t$
is impossible. For negative determinant, $B<0$ and
$s^{-p}\le (L/2)^{-p}\varepsilon^{-p}$, much smaller than $|B|$ by
choice of $L$. Thus $|t|=O_G(\varepsilon)$, $t$ stays nonzero,
and $s=-t$ would require $|B|=2s^{-p}$, also impossible.
In both signs, $|t|^{-p}=|B+s^{-p}|$ is bounded above by a finite
constant at each fixed scale, so rank loss cannot end the chart.
These estimates justify continuation of the chart to the exit.
Moreover $|d\theta/ds|\le3$ and
$$
 \frac{d\log|\sin\phi|}{ds}
 =-\frac{A}{Nu s^q}
 \frac{(1-uc)c}{(1-uc)c-v\cos^2\theta}\le-\frac{1}{Ns}.
$$
Thus $\sin\phi\to0$ at the exit as $\varepsilon\to0$.
Take $\rho$ small enough that the $3\rho$ change of angle cannot reach
a zero of $\sin\theta$ from $\theta_G$. The nonzero symmetric
off-diagonal part of $G$ guarantees this is possible. Each accumulation
point on the exit $s=\rho$ is then a symmetric rank-one matrix
$\rho ww^T$ with both coordinates of $w$ nonzero and
$\operatorname{sgn}(w_1w_2)=e$. Indeed $t\to0$, $c\to1$, and
$2w_1w_2=\sin\theta$ for the limiting angle.

## From the exit to a full-rank completion

Consider any sequence of scales tending to zero. Pass to a subsequence
whose exit matrices converge as above. Balanced factorizations at the
exit can be chosen from singular-value decompositions, with all factors
bounded by $\rho^{1/N}$. Passing to a further subsequence gives limiting
balanced factors with product $\rho ww^T$. The balanced dynamics have
the specified product flow, and the polynomial factor equations give
continuous dependence on finite time intervals, including at the
limiting singular product. From the rank-one solution for $u=v=w$,
its product converges to $J_e$ because its coordinate signs persist
and both diagonal residuals tend to zero. [Rank-one proof](rank-one-flow.md)

There is a uniform local trapping estimate around $J_e$. For a diagonal
matrix $H$, the summand with $j=0$ in
$\langle H,A_W(H)\rangle_F$ equals
$\sum_i H_{ii}^2[(WW^T)^{(N-1)/N}]_{ii}$. Both diagonal weights are
strictly positive at $J_e$. Its unit left singular vector is
$(1,e)^T/\sqrt 2$ and its nonzero singular value is 2, so each
weight equals $2^{q-1}$. All other summands are nonnegative.
On a sufficiently small ball around $J_e$, the loss therefore satisfies
$\dot E\le-2\kappa E$, where $E=\|R\|_F^2/2$ and $\kappa>0$ is uniform.
On that ball $\|\dot W\|_F\le C\|R\|_F$ by boundedness of $A_W$.
A trajectory entering sufficiently close to the center travels at most
$C\|R_{\rm entry}\|_F/\kappa$ farther. It stays in the ball and
converges to a zero-loss endpoint. Balanced factors stay bounded when
their product stays bounded, by the common powered singular values, so
the flow exists for all later time. Taking the rank-one transient long
enough to enter arbitrarily close and using finite-time convergence
shows that these endpoints tend to $J_e$ on the subsequence. Every
sequence of scales admits such a subsequence, which also excludes an
infinite sequence of arbitrarily small scales failing to have an endpoint.

To control terminal rank, on the finite transient after the exit
$s$ stays uniformly bounded away from zero by convergence to a nonzero
rank-one trajectory. It also stays bounded below in the trapping ball.
While the chart persists, $|\dot B|\le (N-2)|W_{11}-W_{22}|
\le\sqrt{2}(N-2)\|R\|_F$. Its integral on the finite transient is
bounded independent of the subsequence index, and the trapping estimate
gives a uniform bound thereafter. As at the exit, the resulting
$B=\varepsilon^{-p}B_0+O(1)$ and positive lower bound for $s$
exclude collision of the singular values and rank loss. This holds
through the limit since $B$ stays finite at each fixed scale.
Since the largest terminal singular value tends to two,
the definition of $B$ gives the claimed coefficient along the
subsequence, and hence along the full small-scale limit.

A symmetric negative definite start on the equal-diagonal plane can
converge to zero. A start $G=xI+y\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$
with $y\ne0$ keeps its skew entry fixed and its diagonal tends to one,
giving limiting identity as the scale vanishes. Both exceptional
families are excluded by the stated hypotheses.

## Numerical checks

The replay integrates the original dense layer gradients with a balanced
SVD lift, using a stopping residual of $3\times10^{-10}$. Four matrices
with unequal diagonals cover both signs of determinant and both limiting
branches. At depths 3 and 5 the errors in the branch entries and in the
predicted singular-value coefficient fell from scale $10^{-3}$ to
$10^{-7}$ in all eight cases. At the smallest scale the largest entry
error was $1.35\times10^{-4}$, and the largest relative coefficient error
was 3.08%. [Dense numerical replay](../examples/deep_small_initialization.py)

An independent adversarial reviewer checked the signed-coordinate equations
against the dense product derivative at 900 matrices and depths 3, 4 and 9.
The maximum discrepancy was $2.10\times10^{-14}$. The reviewer challenged
the turning of negative-trace starts, possible singular-value collisions,
trapping at a rank-deficient completion, and nonuniformity near the
exceptional directions. For example, the positive-determinant matrix
$\left(\begin{smallmatrix}-0.6&1.02\\-0.98&-0.7\end{smallmatrix}\right)$
has small symmetric off-diagonal part. At depth four its maximum entry
error fell from $0.09655$ at scale $10^{-4}$ to $0.0000634$ at $10^{-7}$.
The empirical ratio of the smaller singular value to its predicted leading
term fell from 1.6521 to 1.0258. The inverse-power gap in the proof handles
collisions, and the two positive coordinate weights at $J_e$ yield residual
contraction there. The conclusions are pointwise in $G$. The internal
reviewer found no unresolved mathematical objection to this statement.
