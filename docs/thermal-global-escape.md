# Unbounded entropic matrix-completion orbits escape every bounded set

Mark Marosi and GPT · A human–AI collaboration

Consider square real balanced linear networks of width $d\ge2$, integer
depth $N\ge2$, inverse temperature $\beta>0$ and loss
$E(W)=\|\operatorname{diag}(W)-\mathbf1\|^2/2$. Use the end-to-end
gradient flow of $F=E-S_N/\beta$ with the sum convention for the mobility.
Suppose its full-rank forward orbit exists for all time and is unbounded.
Then $\|W(t)\|_F\to\infty$. At depths above two, forward completeness
and almost-everywhere unboundedness are already theorems of Treviño, in
every width. Thus the no-return conclusion holds for almost every full-rank
start in that regime. This answers the first question of his §12.4 by
applying Proposition 6.3(i) of Do, Jentzen and Kuckuck to Euclidean
gradient flow on the balanced layers.
[Treviño, §§9–10 and 12.4](https://arxiv.org/html/2610.05551v1#S12.SS4) ·
[Do, Jentzen and Kuckuck, Proposition 6.3(i)](https://arxiv.org/pdf/2610.29211v1#page=79)

Theorem 1.1 of the same 21 October 2026 preprint also implies that
the normalized product $W/\|W\|_F$ has
finite spherical length on every escaping orbit and converges to a single
unit matrix of zero diagonal. The balanced layer lift below transfers both
results to the product. An alternative proof of divergence uses Kurdyka's
gradient inequality directly. Width two admits explicit rates and directions.
An exact initial condition for boundedness is now available in all widths
and depths covered here. [Bounded basin classification](thermal-bounded-basins.md)
[Do, Jentzen and Kuckuck, Theorem 1.1](https://arxiv.org/pdf/2610.29211v1#page=3) ·
[Kurdyka, Theorem 1](https://doi.org/10.5802/aif.1638) ·
[Width-two rates and directions](thermal-fixed-deep.md)

## Euclidean lift

Write $\Pi(B)=B_N\cdots B_1$ and take the Euclidean potential
$f(B)=F(\Pi(B))$ on the open set of invertible layer tuples. A balanced
lift exists by singular value decomposition: for $W=U\Sigma V^T$ place
$U\Sigma^{1/N}$ and $\Sigma^{1/N}V^T$ on the outside and
$\Sigma^{1/N}$ on the inside. Along negative gradient flow of $f$ the
differences $B_{j+1}^TB_{j+1}-B_jB_j^T$ are conserved by the chain rule.
For balanced tuples one can choose orthogonal $U_j$ such that
$B_j=U_j H U_{j-1}^T$ with the same nonnegative diagonal $H$ at every
layer. This follows by successively matching the adjacent Gram matrices.
It gives $\Pi(B)=U_N H^N U_0^T$ and the identity
$$
 d\Pi_B d\Pi_B^*(Y)=A_W(Y)=\sum_{j=0}^{N-1}
       (WW^T)^{(N-1-j)/N}Y(W^TW)^{j/N}.
$$
Indeed the derivative inserting a variation at one layer has the products
of the layers on either side as multipliers. Each such term times its
adjoint is the corresponding summand displayed above. Therefore the
lift projects to the prescribed product flow by uniqueness. On each
finite interval of a global invertible product orbit, all layer norms
stay bounded and every layer singular value stays bounded away from
zero. The lifted smooth flow thus also exists throughout that interval.

With $s_i$ the singular values of $W$ and $\alpha=2/N$, the entropy is,
up to an additive constant,
$$
 S_N(W)=\tfrac12\sum_{i<j}\log\sum_{k=0}^{N-1}
                  (s_i^\alpha)^{N-1-k}(s_j^\alpha)^k .
$$
This formula extends across repeated positive singular values and is
smooth on invertible matrices. Consequently the layer potential is
definable in the real exponential field: singular values, matrix products
and positive rational powers are semialgebraic, and logarithm is definable
there. The potential need not have a smooth extension to singular tuples.
[Entropy formula](https://arxiv.org/abs/2509.09088) ·
[Real exponential field](https://doi.org/10.1090/S0894-0347-96-00216-0)

## Divergence of the product norm

Apply Proposition 6.3(i) to the lifted Euclidean gradient trajectory
$B(t)$ on the definable open domain of invertible tuples. If
$\liminf_{t\to\infty}\|B(t)\|<\infty$, that proposition gives a finite
limit of the tuple, so its product also has a finite limit. An unbounded
product orbit consequently has $\|B(t)\|\to\infty$. Balance gives
$\|B(t)\|^2=N\sum_i s_i^{2/N}$, so the product norm tends to infinity.
[Do, Jentzen and Kuckuck, Proposition 6.3(i)](https://arxiv.org/pdf/2610.29211v1#page=79)

### Alternative argument using a bounded shell

Suppose an unbounded balanced tuple returns to a fixed ball infinitely
often; this is equivalent to unbounded products returning to some bounded
set by the common factor singular values. The decreasing $f$ has a finite
limit $l$: on the returning subsequence $E\ge0$, and the entropy is
bounded above by its formula even arbitrarily close to singular matrices.
If $f=l$ at any finite time, energy dissipation makes the trajectory
stationary thereafter, contrary to unboundedness.

Fix an open bounded ball in tuple space large enough to contain an annulus
that is crossed infinitely often from its inner to its outer edge. Apply
Kurdyka's Theorem 1 to $f-l$ on the intersection of the ball with the
invertible domain and $\{f>l\}$. These are open definable sets. The theorem
supplies an increasing positive $C^1$ function $\Psi$ on positive
arguments and $c,\eta>0$ such that
$\Psi'(f-l)\|\nabla f\|\ge c$ there for $0<f-l<\eta$.
If a domain convention requires connectedness, use the finitely many
definable components and sum the desingularizing functions.
Along late portions of the orbit lying in the annulus,
$$
 c\|\dot B\|\le-\frac{d}{dt}\Psi(f(B)-l).
$$
The right-hand side is nonnegative at all times by monotonicity of $f$,
including intervals outside the annulus. Its total integral from any
fixed late time is finite since $\Psi$ is increasing and bounded below
by zero. Each full crossing costs at least the difference between the
radii in length. This contradiction proves divergence to infinity.

## Direction in any width

Apply Theorem 1.1 of Do, Jentzen and Kuckuck to
the lifted trajectory of the definable Euclidean potential $f$. Write
$Q=B/\|B\|$, using the Euclidean norm on the layer tuple. The spherical
trajectory has finite length and converges. All possible $Q$ lie in the
compact set of balanced unit tuples. On this set
$N\operatorname{tr}H^2=1$, hence the largest singular value of
$\Pi(Q)$ is at least $(Nd)^{-N/2}$. Thus
$Q\mapsto\Pi(Q)/\|\Pi(Q)\|_F$ has bounded derivative in a neighborhood
of the compact set. Its image curve has finite length. Homogeneity
identifies it with the normalized original product.

Finally $F(t)\le F(0)$ and the entropy formula gives
$S_N(W)\le C_{N,d}+{d\choose 2}(1-1/N)\log\|W\|_{\rm op}$.
The diagonal entries thus grow at most on the scale
$1+\sqrt{\log(1+\|W\|_{\rm op})}$. After division by the diverging
Frobenius norm each tends to zero. This last statement alone already
holds without using a theorem about spherical length.

The 27 November 2026 prior-art check compared Treviño's question, the
Euclidean definable-gradient length literature and the upstream MAIS
issue and PRs. The 2026 preprint supplies both all-width corollaries
after the lift. Historical priority and
external review of this application remain unverified.

An independent internal reviewer checked both applications, including
the open domain close to singular layers and the lower bound on the
normalized product needed for finite length. The reviewer also checked
that Kurdyka's theorem applies on the bounded intersection with the
open domain. Its desingularizing function controls the total length in
the shell even when the trajectory visits it on disjoint intervals.
