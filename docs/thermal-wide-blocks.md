# Escaping wider networks with positive limiting training loss

Mark Marosi and GPT · A human–AI collaboration

Consider the full fixed-temperature flow of $E-S_N/\beta$, where
$E(W)=\tfrac12\sum_i(W_{ii}-1)^2$, at integer depth $N\ge2$ and inverse
temperature $\beta>0$. Use the sum normalization of the balanced mobility.
For every width $d\ge3$ there are full-rank trajectories that escape to
infinity while their training loss tends to a strictly positive constant.
In every odd width $d\ge3$ there are trajectories on which $d-1$ singular
values tend to infinity and the last tends to zero.

Take any even $b\ge2$ and any $m\ge1$ with $b+m=d$. Fix a real $b\times b$
matrix $J$ with $J^T=-J$ and $J^TJ=I$. For example use a direct sum of
planar quarter-turns. Initialize on the invariant family
$$
 W=\operatorname{diag}(xI_b+yJ,-hI_m),\qquad y_0\ne0,\quad h_0>0 .
$$
Write $\alpha=2/N$, $q=2-\alpha$, $r=\sqrt{x^2+y^2}$ and
$$
 K=(N-1)\big((b-1)/2+m\big),\qquad L=(N-1)(m-1)/2 .
$$
There are $b$ singular values equal to $r$ and $m$ equal to $h$. The
trajectory is globally defined and full rank at all finite times, with
$$
 r(t)\sim\left(\frac{\alpha K}{\beta}t\right)^{1/\alpha},\qquad
 r^2(x-1)\longrightarrow\frac{K}{N\beta},\qquad
 \frac{W}{\|W\|_F}\longrightarrow
 \frac{\operatorname{sgn}(y_0)}{\sqrt b}\operatorname{diag}(J,0_m).
 \tag{1}
$$
Let $h_*\ge0$ be the solution of $N h_*(1+h_*)=L/\beta$. Then
$$
 h(t)\longrightarrow h_*,\qquad E(W(t))\longrightarrow
             \tfrac m2(1+h_*)^2.                                \tag{2}
$$
In particular taking $b=2$ gives positive limiting loss in every width
$d\ge3$. Taking $m=1$ gives a vanishing singular value at infinity in
each odd width $d\ge3$. In this case its rate is
$$
 \begin{aligned}
 N>2:\ &h(t)\sim
 \left(\frac{(1-\alpha)N}{1+(1-\alpha)b/(\alpha K)}t\right)^{-1/(1-\alpha)},\\
 N=2:\ &h(t)\sim C t^{b/K}e^{-2t}\quad\text{for some }C>0.
 \end{aligned}                                                   \tag{3}
$$
These particular invariant families show that positive limiting loss can
occur on an escaping orbit. At depth two, [almost every invertible start has zero limiting loss](thermal-generic-spectrum.md). For greater depths the generic wider case remains open. The odd-width examples
exhibit simultaneous diverging and vanishing singular values. A
permutation-invariant construction gives this behavior in every width
at least three. [Treviño, §12.4](https://arxiv.org/html/2610.05551v1#S12.SS4) ·
[All-width construction](thermal-singular-escape.md)

## The exact coupled equations

For a pair of positive singular values $r,h$, the Menon–Yu entropy
term, up to an additive constant, is
$$
 f(r,h)=\tfrac12\log\sum_{j=0}^{N-1}
                   r^{\alpha(N-1-j)}h^{\alpha j}.
$$
Put $z=(h/r)^\alpha$ and
$\mu(z)=\sum_{j=0}^{N-1}jz^j/\sum_{j=0}^{N-1}z^j$.
Logarithmic differentiation gives $Nr\partial_r f=N-1-\mu$ and
$Nh\partial_h f=\mu$. At equal singular values each index contributes
$(N-1)/2$ to its own logarithmic derivative multiplied by $N$.
Thus for a *single* escaping or trapped singular index,
respectively, the corresponding total coefficients are
$$
 K_r=(b-1)(N-1)/2 + m(N-1-\mu),\qquad K_h=L+b\mu.
$$
These formulas include $r=h$ by symmetry. The product mobility
acts by $Nr^q$ on inputs supported in the first block, and by $Nh^q$
on inputs supported in the second. The two blocks of the Euclidean
entropy gradient are $K_r(xI_b+yJ)/(Nr^2)$ and $-K_h I_m/(Nh)$.
The loss gradient is diagonal with constant entries on each block.
Consequently the full matrix field is tangent to the family; uniqueness
on invertible matrices gives its invariance and the physical equations
$$
 \dot x=Nr^q(1-x)+\beta^{-1}K_r r^{-\alpha}x,\quad
 \dot y=\beta^{-1}K_r r^{-\alpha}y,\quad
 \dot h=h^{1-\alpha}[-Nh(1+h)+\beta^{-1}K_h].                   \tag{4}
$$
The pair terms couple the two blocks even though cross-block product
entries vanish. Their multiplicities determine the surviving scalar
in (2). [Menon and Yu](https://arxiv.org/abs/2509.09088) ·
[Treviño, equations (3)–(7)](https://arxiv.org/html/2610.05551v1#S2)

## Bounds and the expanding block

We have $0<c_0=(b-1)(N-1)/2\le K_r\le K$ and $0\le K_h\le L+b(N-1)$.
The third equation bounds $h$ above by a constant $M_h$. It gives
$\dot h\ge -N(1+M_h)h^q$, which excludes reaching zero in finite
time since $q\ge1$. The sign of $y$ stays fixed and $|y|$ increases.
At $x=M$ and $x=-M$ for a sufficiently large constant $M>|x_0|+2$
the first equation points into $[-M,M]$: after dividing by $Nr^q$,
its thermal contribution has magnitude at most $K/(N\beta M)$ there.
Thus $x$ is bounded. Finally,
$$
 \frac{d}{dt}|y|^\alpha
       =(\alpha/\beta)K_r(|y|/r)^\alpha.
$$
Because $|y|\ge|y_0|$ and $|x|\le M$, this derivative is bounded
above and below by positive constants. These bounds give global
existence and $|y|\to\infty$. Therefore $r/|y|\to1$, $h/r\to0$,
$\mu\to0$ and $K_r\to K$. The last display proves the first asymptotic
in (1).

Differentiating $r^2=x^2+y^2$ gives
$\dot r/r=r^{-\alpha}[N x(1-x)+K_r/\beta]=O(r^{-\alpha})$.
Now $Z=r^2(x-1)$ satisfies
$$
 \dot Z=-[Nr^q-\beta^{-1}K_r r^{-\alpha}-2\dot r/r] Z
               +\beta^{-1}K_r r^q .
$$
The coefficient in brackets grows like $Nr^q$ and the forcing divided
by it tends to $K/(N\beta)$. Variation of constants therefore gives
the second conclusion in (1). Boundedness of $x,h$ and
$r/|y|\to1$ give the stated normalized matrix.

## The negative block and rank collapse

For $m\ge2$, $L>0$, so the third equation of (4) points upward for
all sufficiently small positive $h$, uniformly in time. It follows
that $h$ stays bounded away from zero. On its compact range the
bracket tends uniformly, along the trajectory, to
$-Nh(1+h)+L/\beta$ in the sense that the additive error $b\mu/\beta$
tends to zero. On either side of any sufficiently small neighborhood
of its unique positive zero the velocity eventually points uniformly
toward that neighborhood. Thus $h\to h_*$. For $m=1$ the same
upper comparison above any fixed positive threshold implies $h\to0$.
Together with $x\to1$ these facts prove (2).

For $m=1$, writing $\psi(z)=\mu(z)/z=1+O(z)$ near zero gives
$$
 \frac{\dot h}{h}=-N h^{1-\alpha}(1+h)
             +\frac{b}{\beta r^\alpha}\psi(z).
$$
For $p=1-\alpha>0$, set $g=h^{-p}$. Then
$$
 \dot g=pN(1+h)-\frac{p b}{\beta r^\alpha}\psi(z)g.
$$
In time $\log t$ the variable $g/t$ solves a stable scalar linear
equation with forcing tending to $pN$ and damping tending to
$1+pb/(\alpha K)>0$. Variation of constants gives the claimed
asymptotic in (3).

For $N=2$ we have $\psi(z)=1/(1+z)$ and $\dot h/h=-2(1+h)+
b/[\beta(r+h)]\to-2$. Hence $h$ is exponentially small at late times.
By (1), $x(1-x)=O(r^{-2})$. Here
$\dot r=2x(1-x)+(K-\mu)/\beta$ and $\mu=h/(r+h)$. The difference
$\dot r-K/\beta$ is integrable, giving
$r=(K/\beta)t+C_0+o(1)$. Consequently
$1/[\beta(r+h)]-1/(Kt)=O(t^{-2})$. The derivative of
$\log h+2t-(b/K)\log t$ is integrable, so the centered logarithm
converges to a finite real constant. Exponentiating proves (3).

## Prior work and scope

On 27 November 2026 we checked the literature on fixed-temperature
entropic matrix completion, singular escape at infinity, scaled rotations
and invariant block diagonals, including the public MAIS proposal and
all-state upstream submissions. Treviño gives generic unboundedness
at depths above two, excludes finite rank-deficient limits there,
and poses the wider loss and singular escape questions. Chen, Kotwal
and Menon treat losses that are symmetric functions of the singular
values. The earlier width-two [scaled-rotation calculation](thermal-scaled-rotations.md)
has no trapped singular block. The primary results checked do not give
the coupled block limits (1)–(3). Historical priority remains unverified.
[MAIS 1(c)](https://github.com/Math-for-AI-Safety/MAIS/issues/32) ·
[Treviño, §§9 and 12.4](https://arxiv.org/html/2610.05551v1#S12.SS4) ·
[Chen, Kotwal and Menon](https://arxiv.org/abs/2512.06137)

The [numerical replay](../examples/thermal_wide_blocks.py) compares the reduced ODE
to the original matrix flow, computing all singular pairs in a dense
SVD. Its five cases cover widths 3, 4, and 5, depths 2 through 5, and
one, two, or three negative coordinates. At $t=1.5$ the largest
Frobenius discrepancy was below $9\times10^{-10}$. The reduced
integration checks the asymptotic coefficients through $t=10^6$.

An independent internal reviewer challenged the use of repeated singular
indices when the trapped and expanding blocks coincide or the trapped
singular value nearly vanishes. The polynomial entropy pair and its first
derivatives extend symmetrically at equality, and the finite-time lower
differential bound keeps $h>0$ throughout the logarithmic comparisons.
The reviewer also rederived the block multiplicities, growth law,
positive limiting loss, and the two rates for the vanishing singleton.
