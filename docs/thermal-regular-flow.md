# Low-temperature escape from a regular completion in a width-two linear network

Mark Marosi and GPT · A human–AI collaboration

Fix an integer depth $N\ge2$. Write $D(W)=(W_{11},W_{22})$, let $D^*$
insert a vector on the diagonal, and put $U(W)=(W_{12},W_{21})$. The
loss is $E=\tfrac12|D(W)-\mathbf1|^2$. We use the flow of
$E-\beta^{-1}S_N$ in the balanced product metric. Our full-rank initial
product $W_0$ is fixed while $\beta\to\infty$. Assume its zero-temperature
orbit converges to $P$ in the regular fitted surface
$$
 Z=\{W\in\mathrm{GL}_2(\mathbb R):D(W)=\mathbf1\}.
$$

**Slow motion and first exit.** Let $z(0)=P$ and let $z'=V(z)$ be the
two-dimensional equation below, in slow time $\tau=t/\beta$. On any
compact time interval $[0,T]$ on which $z$ stays in $Z$, there are
$t_0,c,C>0$ such that for every sufficiently large $\beta$,
$$
 \|W_\beta(t)-z(t/\beta)\|_F
 \le C\big(e^{-c(t-t_0)}+\beta^{-1}\big),
 \qquad t_0\le t\le\beta T.                                  \tag{1}
$$
Whenever $t_\beta\to\infty$ and $t_\beta/\beta\to0$, this gives
$W_\beta(t_\beta)\to P$.

Suppose $V(P)\ne0$. For every sufficiently small fixed $\rho>0$, let
$\tau_\rho$ be the first time $\|z(\tau)-P\|_F=\rho$. Choose any fixed
$t_{\rm in}$ sufficiently late that the zero-temperature orbit stays
within $\rho/4$ of $P$ thereafter. The first time $t\ge t_{\rm in}$
at which $\|W_\beta(t)-P\|_F=\rho$ satisfies
$$
 T_\beta(\rho)=\beta\tau_\rho+O(1),\qquad
 \tau_\rho=\rho/\|V(P)\|_F+O(\rho^2).                          \tag{2}
$$
The first estimate holds at fixed $\rho$. The second expands its
coefficient as $\rho\downarrow0$. The entry-time convention allows the
initial training trajectory to start outside the ball.

For $N>2$ the only stationary completion of the projected slow field
is $I$. At $N=2$ its stationary
completions are precisely $\left(\begin{smallmatrix}1&p\\p&1\end{smallmatrix}\right)$
with $|p|<1$. Almost every initial product in the regular basin has a
nonstationary endpoint. The [fixed-scale basin classification](training-basins.md)
shows that the regular basin itself has full Lebesgue measure in
$\mathrm{GL}_2(\mathbb R)$. Thus (2) applies almost surely to an absolutely
continuous initialization, including independent Gaussian product entries at
any fixed positive scale. Constants and admissible radii may depend on
the initial product and depth. A [companion analysis](thermal-small-initialization.md) treats the subsequent
small-initialization limit for generic deep-network rays. At fixed temperature,
the physical flow has a full width-two classification at depth two and sharp
escape rates for generic starts at greater depths.
[Depth two](thermal-fixed-two.md) · [Greater depths](thermal-fixed-deep.md)

## The two-dimensional equation

Write the balanced mobility and the unconstrained entropy velocity as
$$
 A_W(H)=\sum_{j=0}^{N-1}(WW^T)^{(N-1-j)/N}H(W^TW)^{j/N},
 \qquad F(W)=A_W\nabla S_N(W).
$$
With the Frobenius inner product, $A_W$ is self-adjoint positive definite
on invertible matrices. Both $A$ and the entropy are smooth there,
including repeated positive singular values. The physical equation and
the tangent slow field are
$$
 \dot W=-A_W D^*(D(W)-\mathbf1)+\beta^{-1}F(W),\qquad
 V(z)=F(z)-A_zD^*(DA_zD^*)^{-1}D(F(z)).                       \tag{3}
$$
The second term subtracts the component in the metric-normal space
$A_zD^*\mathbb R^2$. Thus $V$ is the gradient of restricted entropy
for the metric induced on $Z$. [Menon and Yu](https://arxiv.org/abs/2509.09088) ·
[Treviño, equations (3)–(7)](https://arxiv.org/html/2610.05551v1#S2)

To evaluate the field from the two missing entries, set
$a=z_{12}$, $b=z_{21}$, $p=(a+b)/2$, $q=(a-b)/2$,
$r=\sqrt{1+q^2}$ and $m=|p|$. From the sum of the squared singular
values and the determinant $r^2-m^2$, the singular values are
$s=r+m$ and $h=|r-m|$. With the removable divided difference understood
at $s=h$ and an irrelevant additive constant omitted, let
$$
 L(a,b)=\tfrac12\log\frac{s^2-h^2}{s^{2/N}-h^{2/N}}.
$$
Form the $2\times2$ blocks $A_{ij}=i A_z j^*$ for $i,j\in\{D,U\}$.
Then (3) in ordinary coordinates is
$$
 (a,b)'=(A_{UU}-A_{UD}A_{DD}^{-1}A_{DU})\nabla_{a,b}L.        \tag{4}
$$
This follows by block multiplication. The matrix in parentheses is
positive definite as the Schur complement of $A_{DD}$. To compute the
blocks, if $z=O_1\operatorname{diag}(s_1,s_2)O_2^T$, $A_z$ multiplies
entry $(i,j)$ in these singular frames by
$\sum_{\ell=0}^{N-1}s_i^{2(N-1-\ell)/N}s_j^{2\ell/N}$.

## Stationary completions

By (4), stationarity is equivalent to $dL=0$. In $(r,m)$ coordinates
scaling both arguments by $\lambda>0$ adds $(1-1/N)\log\lambda$ to
$L$. When $pq\ne0$, the map $(p,q)\mapsto(r,m)$ is locally invertible
and the radial derivative rules out stationarity. For $p=0$,
$s=h=r$ gives $L=\tfrac12\log N+(1-1/N)\log r$. Its $q$ derivative
vanishes only at $q=0$. The origin $(p,q)=(0,0)$ is stationary because
$L$ is smooth and even in each variable.

For $q=0$ and $m>1$ the two singular values are $m+1,m-1$.
The divided difference inside the logarithm is a sum of monomials of
positive total degree in $s^{2/N},h^{2/N}$ with positive coefficients.
Both arguments strictly increase with $m$, giving a positive derivative.
For $q=0$ and $0<m<1$ the singular values are $1+m,1-m$. At $N>2$
the entropy is symmetric and strictly concave in the singular values.
Its restriction to this line has derivative zero at zero and negative
derivative for every $m>0$. At $N=2$ the divided difference reduces to
$s+h=2$ on this whole segment. The $q$ derivative vanishes by evenness.
The endpoints $m=1,q=0$ are singular and excluded. This yields the
two stationary sets stated above. [Chen, Kotwal and Menon, Theorem 1.9](https://arxiv.org/html/2512.06137v1#S1)

## Tracking the endpoint of the fast flow

Projection along fast trajectories is classical in singular perturbation
theory. We give the local regularity and error estimates to specify
the initial layer and the error in physical exit time.
[Fenichel](https://doi.org/10.1016/0022-0396%2879%2990152-9) ·
[Coordinate-independent reduction, Proposition 1](https://link.springer.com/article/10.1007/s00332-020-09610-3)

In coordinates $d=D(W)-\mathbf1$, $b=U(W)$, write
$C=A_{DD}$, $H=A_{UD}$. The fast (zero-temperature) field has equations
$\dot d=-Cd$, $\dot b=-Hd$. On a compact regular patch $C\ge cI$,
all coefficients and their derivatives are bounded, and
$|d(t)|\le e^{-ct}|d(0)|$ up to departure from the patch. The total
change in $b$ is at most $\|H\|_\infty |d(0)|/c$. Thus in sufficiently
small tubes over a smaller patch the fast trajectory exists for all
time and has a limiting endpoint $\pi(W)\in Z$, with
$|W-\pi(W)|\le C_1|d|$. Overlaps agree by uniqueness.

Here $\pi$ is $C^2$. Differentiate the fast equations with respect to
initial conditions. For a first variation $\xi=(\alpha,\eta)$ of $(d,b)$,
$$
 \dot\alpha=-C\alpha-(\partial C[\xi])d,\qquad
 \dot\eta=-H\alpha-(\partial H[\xi])d.
$$
The evolution operator of $\dot v=-C(t)v$ has norm at most $e^{-c(t-s)}$
between $s$ and $t$, from the derivative of $|v|^2$. Variation of
constants bounds $\int_0^t|\alpha|$ by a constant times
$|\xi(0)|+\int_0^t|d||\xi|$. The same upper bound holds for
$|\alpha(t)|+|\eta(t)|$. Grönwall and integrability of $d$ bound
$\xi$ uniformly. Substitution gives $|\alpha(t)|=O((1+t)e^{-ct})$
for bounded initial variations. The second equation then shows $\eta$
has a uniformly convergent limit. The second variation satisfies the
same linear equations with extra forcing bounded in both components by
a constant times $|d||\xi_1||\xi_2|+|\alpha_1||\xi_2|+|\alpha_2||\xi_1|$.
This is $O((1+t)e^{-ct})$. The identical integral bound yields bounded
second variations, normal part $O((1+t)^2e^{-ct})$ and a uniformly
convergent tangential part. These uniform derivative limits on smaller
tubes prove the asserted regularity.

Write $f_0=-A_WD^*d$. Constancy along fast trajectories gives
$\pi'(W)f_0(W)=0$. At $z\in Z$ the derivative $\pi'(z)$ is the identity
on the tangent space, since $\pi$ fixes $Z$. Differentiating the
constancy identity there shows $\pi'(z)$ annihilates
$\operatorname{im}f_0'(z)=\operatorname{im}(A_zD^*)$. These subspaces
are complementary because $DA_zD^*$ is positive definite. This proves
$\pi'(z)F(z)=V(z)$ and shows $\pi$ is a submersion in an open tube of $Z$.

Set $\delta=1/\beta$. Cover the compact slow curve by such tubes and
take $t_0$ so large that the unperturbed orbit is sufficiently close
to $P$. Fixed-time continuous dependence gives
$W_\beta(t_0)=W^0(t_0)+O(\delta)$, where $W^0$ denotes the unperturbed
orbit. In particular $\pi(W_\beta(t_0))=P+O(\delta)$.
As long as the trajectory remains in the tubes,
$$
 |d(t)|\le e^{-c(t-t_0)}|d(t_0)|+C_2\delta,\qquad
 \frac{d}{dt}\pi(W_\beta(t))=
 \delta\big(V(\pi(W_\beta(t)))+O(|d(t)|)\big).
$$
The first estimate follows from the forced diagonal equation. The
second uses $C^2$ regularity of $\pi$ and the bound on $|W-\pi(W)|$.
Compare it to $z(t/\beta)$, whose value at $t_0$ differs from $P$ by
$O(\delta)$. Integration up to $T/\delta$ gives
$\delta\int_{t_0}^{T/\delta}|d(t)|dt=O(\delta)$.
Grönwall bounds the difference of the two slow curves by $O(\delta)$.
Since the reference curve lies in the interior of its union of tubes,
choosing $|d(t_0)|$ sufficiently small and then $\delta$ small closes
the estimate by continuation. Adding $|W-\pi(W)|$ proves (1).

When $V(P)\ne0$, $z(\tau)-P=\tau V(P)+O(\tau^2)$, and for small
positive slow times the radial derivative tends to $\|V(P)\|_F>0$.
This proves transversality and the small-$\rho$ expansion in (2).
There is no earlier exit after $t_{\rm in}$. On any fixed initial
interval this follows by continuous dependence. Then choose a fixed
time late enough to make the exponential term in (1) smaller than
$\rho/4$ and use (1) while the slow distance is at most $\rho/2$.
On the remaining interval near the first crossing the error in (1) is
$O(\delta)$, since the slow time is bounded away from zero. A positive
lower bound on the radial derivative places the first crossing within
$O(\delta)$ of $\tau_\rho$ in slow time. This gives the bounded
physical-time remainder.

Finally the sets of stationary completions found above have area zero in
$Z$. Their inverse images under the local submersion $\pi$ have
four-dimensional measure zero by the submersion theorem in countably
many charts. Every orbit in the regular basin reaches such a tube at
some nonnegative integer time. Finite-time smooth fast flow maps are
local diffeomorphisms wherever defined. Pulling the null sets back
through these maps and taking their countable union proves the
almost-everywhere assertion for initial products.

## Scope and prior work

On 27 November 2026 we checked MAIS issue 32, the public issue and
pull-request history, the entropy and metric papers and the literature
on constrained motion, metastability and escape rates for diagonal
completion. Treviño asks for this time scale and its initialization-scale
dependence. His generic finite-temperature result at depth above two
gives unbounded supremum norm. Chen, Kotwal and Menon treat spectral
losses and establish the entropy concavity used here. The general
projection principle predates these works. This note computes the slow
equation and the stationary completions for diagonal loss, and deduces
the local exit law at fixed full-rank initialization. The [initialization-scale analysis](thermal-small-initialization.md) applies the local
equation to generic deeper-network endpoints near the rank boundary.
[Original question](https://github.com/Math-for-AI-Safety/MAIS/issues/32) ·
[Treviño, §12.2](https://arxiv.org/html/2610.05551v1#S12.SS2) ·
[Chen, Kotwal and Menon](https://arxiv.org/abs/2512.06137) ·
[Scaled-rotation family](thermal-scaled-rotations.md)

The [numerical replay](../examples/thermal_regular_flow.py) integrates the full
four-component matrix ODE at three nonfitted starts, using a dense
singular value decomposition. For the slow calculation it assembles
the induced metric from the inverse mobility and differentiates the
restricted entropy numerically. With $\rho=0.08$ and $\beta=300,900,2700$,
the predicted slow exit times were $0.262601,0.178573,0.084894$ at depths
2, 3 and 5 respectively, including a negative-determinant completion at
depth 3. All nine absolute physical-time discrepancies were below 0.49.
These floating-point integrations illustrate the written estimates.

An independent internal reviewer challenged the bounded remainder in
physical exit time. An error of order $\beta^{-1}\log\beta$ in tangent
position during the initial adjustment could give an error of order
$\log\beta$ in that time. Constancy of $\pi$ along the unperturbed
flow removes the fast tangential component, and the accumulated forcing
$\delta\int|d|$ is $O(\delta)$. Transversality converts this into the
claimed $O(1)$ time bound. The reviewer also checked regularity of $\pi$,
the null-set argument, entropy concavity and the scaled-rotation special
case. The stationary points classified here refer to (4). At $I$ the
finite-temperature matrix field itself is nonzero.
