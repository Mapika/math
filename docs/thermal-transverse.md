# Transverse modes along singular escape in diagonal matrix completion

Mark Marosi and GPT · A human–AI collaboration

For every integer depth $N\ge2$, width $d\ge3$, and inverse temperature
$\beta>0$, consider the finite-temperature end-to-end flow with observed
loss $E(W)=\tfrac12\sum_i(W_{ii}-1)^2$. Take any trajectory of the
[symmetric singular-escape family](thermal-singular-escape.md).
Write $b=d-1$, $L=b-1$, $e=\mathbf1_b/\sqrt b$ embedded in the first
$b$ coordinates, and $f=e_d$. In these coordinates the reference is
$$
 W=\operatorname{diag}(aee^T-c(I_b-ee^T),-h),\qquad
 x=(a-Lc)/b,\quad a,c,h>0 ,
$$
where $ee^T$ in the active block denotes the $b$-dimensional
projection. Its active diagonal is $x$, its isolated diagonal is $-h$,
and as physical time $t\to\infty$,
$$
 x\to1,\quad h\to0,\quad a/c\to L,\quad
 c^\alpha/t\to C,\qquad
 \alpha=2/N,\quad C=\frac{\alpha(N-1)\binom d2}{\beta(L^\alpha+L)}.
$$

**The off-block variational equation.** Take $u=e$ or any unit active
$u\perp e$. Let $w=\sigma s$ be its signed eigenvalue, with
$(\sigma,s)=(1,a)$ or $(-1,c)$, and put $v=-h$. For each
$\tau\in\{-1,1\}$ the constant matrix
$T_\tau=uf^T+\tau fu^T$ spans an invariant line of the linearized
flow along the entire trajectory. Write its perturbation as $zT_\tau$,
with $z(0)\ne0$. Whenever $v-\tau w\ne0$,
$$
 \frac{d}{dt}\log\left|\frac{z}{v-\tau w}\right|
 = m_N(s,h)\frac{-1-h-\tau(x-1)}{v-\tau w},\qquad
 m_N(s,h)=\sum_{j=0}^{N-1}s^{\alpha(N-1-j)}h^{\alpha j}.        \tag{1}
$$
In particular, with $k=L$ on the positive eigenline and $k=1$ on the
negative eigenspace,
$$
 \lim_{t\to\infty}\frac{\log |z(t)|}{t^{N/2}}
 =\tau\sigma\,\alpha k^{1-\alpha} C^{(1-\alpha)/\alpha}.        \tag{2}
$$
The $2(d-1)$ dimensions coupling the two blocks split equally into
growth and decay. The growing directions are symmetric on the
positive active eigenline and antisymmetric on the negative active
eigenspace. At depth two the rates in (2) are exactly $+1$ and $-1$.
At larger depths the logarithm has order $t^{N/2}$ even after
dividing the perturbation by the growing matrix norm.

**A nonlinear departure.** Rotate $e$ into $f$ through any angle
$0<\theta_0<\pi/2$ at time zero by orthogonally conjugating $W(0)$;
leave their common perpendicular space fixed. For the resulting
solution $\widetilde W(t)$,
$$
 \limsup_{t\to\infty}\|\widetilde W(t)-W(t)\|_F=\infty .     \tag{3}
$$
These perturbations can be arbitrarily small initially. The separation in
(3) is measured in the original product coordinates.
The long-time behavior of general nonlinear perturbations at depths
greater than two remains open.

## Rotations in the variational equation

Put $G(W)=\operatorname{diag}(W_{ii}-1)$ and write the field with a
separate residual input as $F(W,G)=-\mathcal A_W(G)+B(W)$, where
$B=\beta^{-1}\mathcal A_W(\nabla S_N)$ is the entropy drift. The field
is equivariant under simultaneous left and right orthogonal
transformations of its two arguments, and under transposition. This
follows from the balanced mobility
$$
 \mathcal A_W(G)=\sum_{j=0}^{N-1}
 (WW^T)^{(N-1-j)/N}G(W^TW)^{j/N}
$$
and the singular-value dependence of the entropy. The physical flow
uses $F(W,G(W))$. Its residual derivative vanishes on every off-block
perturbation. [Menon and Yu](https://arxiv.org/abs/2509.09088) ·
[Treviño, §2](https://arxiv.org/html/2610.05551v1#S2)

Fix an active orthonormal eigenbasis containing $e$ and $u$. In this
basis both $W$ and $G(W)$ are diagonal. With $G$ held fixed their
field derivative commutes with conjugation by every diagonal sign
matrix, since each such matrix fixes these two inputs. Thus the pair
space spanned by $uf^T$ and $fu^T$ is invariant: sign changes multiply
both by the same character, distinct from the character of any other
unordered pair and from that of the diagonal matrices. Transposition
then splits the pair into the $T_\tau$ lines. On these lines the frozen
and physical derivatives agree. This argument includes repeated
positive singular values and early crossings of $h$ with $s$.

For the scalar rate use $J=uf^T-fu^T$ and make the auxiliary rotation
$W(\eta)=\exp(\eta J)W\exp(-\tau\eta J)$. Its first variation is
$(v-\tau w)T_\tau$. Rotating the residual by the same rule gives
first variation $[-1-h-\tau(x-1)]T_\tau$; the actual diagonal
residual has first variation zero. By equivariance and linearity
in the residual, correcting the co-rotated field to the physical
one adds the mobility applied to this residual variation. On the
pair space the mobility multiplier is $m_N(s,h)$. The field itself
has entries $\dot w,\dot v$ on the selected two eigenvectors.
Consequently, if $\dot z=\lambda_\tau z$,
$$
 (v-\tau w)\lambda_\tau=\dot v-\tau\dot w+
 m_N(s,h)[-1-h-\tau(x-1)] .
$$
This proves (1) wherever the gap is nonzero. Smoothness on invertible
matrices keeps the linear equation regular at early equalities;
the gap is nonzero on a tail since $s\to\infty$ and $h\to0$.

The right side of (1) is asymptotic to $\tau\sigma s^{1-\alpha}$.
Indeed $m_N(s,h)/s^{2-\alpha}\to1$, the residual numerator tends
to $-1$ and $(v-\tau w)/s\to-\tau\sigma$. Since
$s\sim k(Ct)^{1/\alpha}$, integration gives the coefficient in (2).
The logarithm of the gap is $O(\log t)$; the same bound holds for
the logarithm of the reference norm. Both disappear on the scale
$t^{1/\alpha}$.

## A finite rotation leaves an absolute neighborhood

The symmetric matrices invariant under permutations of the first $b$
coordinates form an invariant subspace of the flow, by transpose and
permutation equivariance for the physical diagonal loss. On this space
the active subspace perpendicular to $e$ remains scalar, and the plane
spanned by $e,f$ carries a symmetric two-by-two matrix. At the rotated
initial condition the plane has eigenvalues $s>0$ and $-j<0$.
Inertia is fixed at each finite time since the solution stays
invertible. Forward completeness and finite-time preservation of
rank are established in the [bounded-basin note](thermal-bounded-basins.md)
at depth two and by [Treviño, Theorem 1.1](https://arxiv.org/html/2610.05551v1#S1)
at greater depths. Let $(\cos\theta,\sin\theta)$ be the positive
eigenvector in the $e,f$ basis, and choose the perpendicular
negative eigenvector $(-\sin\theta,\cos\theta)$.

Write $g,k$ for the active and isolated physical residuals of
$\widetilde W$. In the eigenbasis, the residual cross entry equals
$(k-g)\sin\theta\cos\theta$. The entropy drift is diagonal there.
The corresponding velocity entry from rotation of the eigensystem
is $(s+j)\dot\theta$. Therefore
$$
 \dot\theta=\frac{m_N(s,j)(g-k)}{s+j}\sin\theta\cos\theta .
$$
The angle remains in $(0,\pi/2)$ at every finite time, by boundedness
of its coefficient on compact time intervals. Suppose there were a finite bound on the distance
from the reference on a tail. Let $-\widetilde c$ be the repeated
negative eigenvalue on the orthogonal complement of $e$ in the
active block. Weyl's inequality in the plane and the bound on the
orthogonal complement give
$$
 s=a+O(1),\quad j=h+O(1)=O(1),\quad \widetilde c=c+O(1).
$$
The $ef$ and $ff$ entries in the $e,f$ plane are bounded, and the
second row of the positive eigenvector equation gives
$\tan\theta=\widetilde W_{fe}/(s-\widetilde W_{ff})=O(s^{-1})$.
Both physical residuals $g,k$ are bounded by the same tube assumption.

Set $X=(s-L\widetilde c)/b$. The active observed residual is
$g=X-1-(s+j)\sin^2\theta/b=X-1+O(1/s)$. In the instantaneous
eigenbasis the residual in the positive eigenline equals
$g+(k-g)\sin^2\theta$ and on the negative active eigenspace it
equals $g$. With $q=2-\alpha$ the eigenvalue equations therefore give
$$
 \dot X=-F g+\frac{N}{b}s^q(g-k)\sin^2\theta+O(s^{1-\alpha}),
 \qquad F=\frac{N}{b}(s^q+L\widetilde c^q).
$$
For the error term, each scalar entropy drift on an active singular
value $v$ has magnitude at most
$\beta^{-1}(d-1)(N-1)v^{1-\alpha}$ by the entropy pair formula.
These diagonal velocity identities hold also if two singular values
coincide, since their signed invariant subspaces here are fixed by
the permutation symmetry or distinguished by the opposite eigenvalue
sign. As $F\asymp s^q\to\infty$ and $\theta=O(1/s)$, it follows that
$\dot X=-F(X-1)+o(F)$. Scalar comparison shows $X\to1$ and $g\to0$.
But $k=(s+j)\sin^2\theta-j-1\le -1+O(1/s)$. On a sufficiently
late tail $g-k>1/2$, so $\theta$ is increasing there. This
contradicts $\theta\to0$ and proves (3).

## Prior art and scope

The prior-art check on 27 November 2026 covered perturbations that couple
the collapsing coordinate to the expanding block during singular escape.
The original MAIS proposal concerns width two. Treviño's wider problem
asks about generic limiting loss and classification of singular escape
at infinity. Theorem 7.3 and Corollary 7.4 compute off-diagonal
stability at finite full-rank equilibria. The derivative of the
mobility times the ordinary gradient can contribute along a moving
trajectory. Menon and Yu supply the mobility and entropy expressions;
Chen, Kotwal and Menon study objectives symmetric in the singular
values. Searches for transverse stability at infinity, singular-vector
perturbations, diagonal completion, and finite-temperature balanced
matrix flows, together with open and closed MAIS issues and pull
requests, located no prior rate for this specific family.
[Treviño, §7](https://arxiv.org/html/2610.05551v1#S7) ·
[Treviño, §12.4](https://arxiv.org/html/2610.05551v1#S12.SS4) ·
[Menon and Yu](https://arxiv.org/abs/2509.09088) ·
[Chen, Kotwal and Menon](https://arxiv.org/abs/2512.06137) ·
[MAIS proposal](https://github.com/Math-for-AI-Safety/MAIS/issues/32)

The [numerical replay](../examples/thermal_transverse.py) checks all off-block
axes by central differences of the full dense product field, including
a repeated active singular value equal to the singleton. Three
width/depth pairs $(3,2),(4,3),(5,5)$ gave scaled discrepancies below
$5\times10^{-10}$. Dense nonlinear integrations starting with an
angle of $0.004$ radians crossed distance $0.2$ by times $1.744$,
$0.513$ and $0.191$ respectively. Separate quadratures of (1) along
the reduced orbit through $t=10^5$ approximate the coefficients of
(2) to relative error below $1.3\times10^{-4}$. The dense runs test
finite times. The assertions about all late times use the proof.

An independent internal reviewer challenged whether a large reference
eigenvalue could conceal a rotation of the perturbed positive
eigenvector while the two matrices stay at bounded distance. Under
that assumption the bounded $ef,ff$ entries force $\theta=O(1/s)$.
The damped equation for $X$ then forces the active diagonal to fit,
so the exact angular equation makes the positive angle increase. The
reviewer checked this contradiction for every finite bound, including
coinciding absolute singular values in distinct signed eigenspaces,
and checked the linearized rotation identity and its physical-time
rates. External peer review and historical priority remain unverified.
