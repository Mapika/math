# Which escape directions fit the observed diagonal at greater depths?

Mark Marosi and GPT · A human–AI collaboration

Consider the balanced depth-$N$ flow of $E-S_N/\beta$ on invertible
real $d\times d$ products, with $E(W)=\tfrac12\sum_i(W_{ii}-1)^2$,
integer $N>2$, $d\ge2$, and $\beta>0$. Let $\alpha=2/N$,
$p=1-\alpha$, $q=2-\alpha$, and $\nu=N-1$. Along every unbounded
full-rank orbit the product norm tends to infinity and
$D=\lim W/\|W\|_F$ exists. We use the [balanced-layer application](thermal-global-escape.md)
of the definable-gradient-trajectory theorems of
[Do, Jentzen and Kuckuck](https://arxiv.org/abs/2610.29211).

Suppose that for each index $i$ at least one of the $i$th row and
$i$th column of $D$ is nonzero. Then the following hold.

* Every observed diagonal entry converges to one, with residual
  $O(t^{-N/2})$. The sum of powers of singular values satisfies
  $J(W)=\sum_j\sigma_j(W)^\alpha=bt+c+o(1)$ for a constant $c$,
  where $b=\alpha\nu\binom d2/\beta$.
* The limiting direction has rank at least $d-1$. In particular every
  escaping matrix in width at least three with a rank-one limiting
  direction must have an index whose row and column both vanish in
  that direction.
* The limit $K=\lim t^{-N/2}W=(b/J(D))^{1/\alpha}D$ determines
  the leading diagonal residual and satisfies a finite-dimensional
  matrix equation given below.

Consequently any persistent positive loss along an escaping trajectory
requires a coordinate whose row and column both vanish in the limiting
direction. The hypothesis is automatic for an invertible initial
matrix invariant under simultaneous permutation of its rows and columns
by a transitive group, provided its orbit is unbounded. Within this
class all initial products outside the positive and negative definite
symmetric cones escape, fit the full diagonal, and have limiting
direction of rank at least $d-1$. This includes every real invertible
circulant outside those cones and applies to noncommutative permutation
symmetry algebras too. These claims leave open whether almost every
unstructured product meets the hypothesis.

## The diagonal residual equation

Let $P$ extract the observed diagonal as a vector and $P^*$ insert a
diagonal vector as a matrix. Write $r=PW-\mathbf1$, $A_W$ for balanced
mobility, $Y(W)=A_W\nabla S_N/\beta$, and $B_W=PA_WP^*$. Thus
$$
 W'=Y(W)-A_W P^*r,\qquad r'=-B_W r+PY(W).
$$
In singular frames $W=U\operatorname{diag}(s_i)V^T$, the map $Y$ is
$$
 Y(W)=\beta^{-1}U\operatorname{diag}(s_i^p M_i)V^T,\quad
 M_i=\sum_{j\ne i}
 \frac{\sum_{k=0}^{\nu}k\,s_i^{\alpha k}s_j^{\alpha(\nu-k)}}
      {\sum_{k=0}^{\nu}s_i^{\alpha k}s_j^{\alpha(\nu-k)}} .
$$
For positive $s_i$ a zero partner contributes $\nu$. Define each
entire coefficient $s_i^pM_i$ to be zero when $s_i=0$. This is a
continuous extension: the $M_i$ are uniformly bounded, and $p>0$.
At a repeated positive singular value its coefficients coincide.
Compactness of the singular frames and these properties give a
well-defined continuous matrix map even at rank loss. $Y$ is homogeneous
of degree $p$ under positive scaling. The metric mobility
$$
 A_W H=\sum_{j=0}^{N-1}(WW^T)^{(N-1-j)/N}H(W^TW)^{j/N}
$$
is continuous on all matrices, with the zeroth power taken as the
identity, and is homogeneous of degree $q$.
[Menon and Yu](https://arxiv.org/abs/2509.09088) ·
[Treviño, §2](https://arxiv.org/html/2610.05551v1#S2)

The first and last summands of this positive semidefinite operator give
$$
 B_D\succeq\operatorname{diag}\big(P(DD^T)^{q/2}
                                     +P(D^TD)^{q/2}\big).
$$
Here $P(DD^T)^{q/2}$ means the vector of diagonal entries of
$(DD^T)^{q/2}$. The $i$th entry of that power is zero exactly when
the $i$th row of $D$ is zero; the second term tests the column.
Thus $B_D$ is positive definite under the hypothesis. If both the
row and column vanish at $i$, then $A_D(e_ie_i^T)=0$ by the
displayed sum, so the condition also characterizes invertibility of
the observed mobility $B_D$.

With $s=\|W\|_F\to\infty$, continuity gives $B_W\succeq c_1s^q I$ and
$\|Y(W)\|\le c_2s^p$ on a tail. Hence the upper derivative of
$\|r\|$ is bounded by $-c_1s^q\|r\|+c_2s^p$. Since $p=q-1$,
outside any fixed positive residual ball this derivative eventually
points strictly inward with arbitrarily large magnitude. Thus $r\to0$.

In positive singular frames $A_W\nabla J=2W$ and
$\langle W,\nabla S_N\rangle=(\nu/N)\binom d2$. Therefore
$$
 J'=b-2\sum_i (1+r_i)r_i \longrightarrow b.
$$
It follows that $J/t\to b$ and $t^{-1/\alpha}W\to K$ as stated,
with $J(K)=b$ and $P K=0$. This argument uses the entire set of
$\binom d2$ entropy pairs along the full-rank solution.

## The scaled residual and the loss of two singular values

Write $Z(t)=t^{-1/\alpha}W(t)$ for $t>0$, $y=t^{1/\alpha}r$ and
$y_*=B_K^{-1}P Y(K)$. The exact equation is
$$
 y'=\frac{y}{\alpha t}
    +t^{q/\alpha}\big[-B_{Z(t)} y+P Y(Z(t))\big].
$$
Here $B_{Z(t)}\to B_K\succ0$. Applied to $y-y_*$, the norm
inequality gives damping at least $c_3t^{q/\alpha}$ and forcing
$o(t^{q/\alpha})$. The same inward-ball argument proves
$y\to y_*$. Since $1/\alpha>1$, $J'-b=O(t^{-1/\alpha})$ is
integrable, which proves the additive constant in $J$.

The full matrix equation now gives
$t^{-p/\alpha}W'\to Y(K)-A_K P^*y_*$. Integrating this limit and
using $1+p/\alpha=1/\alpha$ yields the profile equation
$$
 \frac{1}{\alpha}K=Y(K)-A_K P^*B_K^{-1}P Y(K).
 \tag{1}
$$
Let $k_i>0$, $1\le i\le m$, be the positive singular values of $K$
with unit pairs $(u_i,v_i)$. Taking the corresponding diagonal
singular-frame entries of (1), then multiplying by $k_i^{\alpha-1}$
and summing, gives
$$
 \frac{J(K)}{\alpha}
 =\frac1\beta\sum_{i=1}^m M_i(K)
    -N\sum_{i=1}^m k_i u_i^T P^*y_* v_i
 =\frac{\nu}{\beta}
    \left[\binom d2-\binom{d-m}2\right].
$$
Indeed the loss term vanishes because $PK=0$. An active pair counts
$\nu$ in total, and an active/zero pair counts $\nu$ on its active
index. Pairs of two zero singular values have no active index.
Comparing with the preceding full-rank radial limit $J(K)=b$ forces
$\binom{d-m}2=0$, thus $m\ge d-1$.

## Permutation-invariant initial products

For a transitive permutation group $G$, suppose $\pi W(0)\pi^T=W(0)$
for every permutation matrix $\pi$ in $G$. Equivariance and uniqueness
preserve this property, hence it also holds for the limiting direction.
Its row norms are equal by transitivity, so each equals $1/\sqrt d$.
The [bounded-basin classification](thermal-bounded-basins.md) says the
orbit is bounded precisely when the initial orthogonal polar factor is
diagonal. That polar factor commutes with the same group. A diagonal
orthogonal matrix commuting with a transitive group is $I$ or $-I$,
corresponding exactly to symmetric positive or negative definite
products. The previous conclusions now apply to every other invertible
matrix in this invariant space.

## The rank bound is attained in every odd width

Let $d=m+1$ be odd, $m\ge2$. Put $P_0=\mathbf1\mathbf1^T/d$ and
choose a real skew matrix $T$ with $T^2=-(I-P_0)$ and $T P_0=0$.
It exists by pairing an orthonormal basis of $\mathbf1^\perp$.
For either sign $\epsilon$, take
$$
 W=\epsilon h P_0+x(I-P_0)+yT,\qquad h,y>0 .
$$
Its repeated active singular value is $s=(x^2+y^2)^{1/2}$, with
multiplicity $m$, and the last singular value is $h$. Every observed
residual equals $g=(mx+\epsilon h)/d-1$.
For sufficiently large $y(0)$ and sufficiently small $h(0)/y(0)$,
with $g(0)=0$, the trajectory stays invertible, fits the full
diagonal and satisfies
$$
 \frac{W}{\|W\|_F}\to\frac{T}{\sqrt m},\qquad
 s\sim\left[\frac{\alpha d\nu}{2\beta}t\right]^{1/\alpha},
 \qquad h\sim c_*t^{N(d-1)/(d(N-1))},\quad c_*>0 .             \tag{2}
$$
Thus all physical singular values diverge; the rank of the normalized
direction is $d-1$. Every row of that direction is nonzero because
$TT^T=I-P_0$.

For $z=(h/s)^\alpha$ let
$\mu(z)=\sum_{k=0}^\nu k z^k /\sum_{k=0}^\nu z^k$,
$M_h=m\mu(z)$, $M_0=(m+1)\nu/2$ and $M_s=M_0-\mu(z)$.
Normality makes the ordinary residual $gI$ diagonal in the common
complex eigenbasis; its velocity on either conjugate active mode is
$-N s^q g$. The entropy drift multiplies that complex eigenvalue by
$M_s/(\beta s^\alpha)$. On the real mode its sign is $\epsilon$.
Consequently the invariant equations are
$$
 \dot x=-Ns^q g+xM_s/(\beta s^\alpha),\quad
 \dot y=yM_s/(\beta s^\alpha),\quad
 \dot h=-N\epsilon h^q g+h^{1-\alpha} M_h/\beta .
$$
The full-rank theory gives existence at every finite time. In
particular $y$ increases and $h$ remains positive. Differentiation
gives $\dot g=-F g+H$ with
$$
 F=(N/d)(ms^q+h^q),\quad
 H=[mxM_s/s^\alpha+\epsilon h^{1-\alpha}M_h]/(d\beta).
$$
For $v=(h/y)^\alpha$ the same equations yield the exact identity
$$
 \dot v=\frac{\alpha}{\beta y^\alpha}
   [M_h-zM_s-N\beta\epsilon h g].                                 \tag{3}
$$
As $z\downarrow0$, $\mu(z)=z+O(z^2)$ and
$M_h-zM_s=(m-M_0)z+O(z^2)$. Here $M_0>m$ at every depth $N>2$.

Choose an invariant region $|yg|\le K$, $h/y\le\eta$,
$y\ge Y_0$. The constants can be fixed in that order. Whenever
$h/y\le1$, $|yg|\le K$ and $Y_0$ is sufficiently large compared
with $K,d$, the identity $mx=d(1+g)-\epsilon h$ gives $s\le2y$.
Thus $F\ge c_1 y^q$, $|yH|\le c_2 y^q$ and
$0<\dot y/y\le c_3 y^{-\alpha}$, with constants independent of
$K,\eta,Y_0$. In
$(yg)'=-(F-\dot y/y)yg+yH$ these bounds point strictly inward
at $|yg|=K$ once $K>2c_2/c_1$ and $Y_0$ is sufficiently large.
Also
$$
 |hg|/z\le 2^\alpha K(h/y)^{1-\alpha}.
$$
Choose $\eta>0$ sufficiently small that the bracket in (3) is
at most $-c_4 z$ throughout the region. Since
$2^{-\alpha}v\le z\le v$, (3) points inward at $h/y=\eta$ and
$\dot v\le-c_5 v/y^\alpha$. With $y$ increasing, these simultaneous
boundary inequalities prove invariance from the stated initial data.

Now $(y^\alpha)'=\alpha M_s(y/s)^\alpha/\beta$ is bounded above and
below by positive constants inside the region. Thus $y^\alpha\asymp t$
on the tail, and integration gives $v=O(t^{-\delta})$ for some
$\delta>0$. The diagonal identity then gives
$x/y=O(y^{-1}+h/y)$, which decays as a power of $t$ too.
Consequently for some $0<\delta_1<1$,
$$
 (y^\alpha)'=\alpha M_0/\beta+O(t^{-\delta_1}),\qquad
 y^\alpha(\log h)'=m/\beta+O(t^{-\delta_1}).
$$
For the second estimate use
$y^\alpha h^{1-\alpha}|g|\le K(h/y)^{1-\alpha}$, and
$y^\alpha h^{-\alpha}M_h=m(y/s)^\alpha(1+O(z))$.
The first estimate gives $y^\alpha=(\alpha M_0/\beta)t+
O(t^{1-\delta_1})$. Hence
$(\log h)'=m/(\alpha M_0 t)+O(t^{-1-\delta_1})$.
Integration yields the finite positive prefactor in (2).

## Prior work and scope

Treviño's
Theorem 1.1 gives generic unboundedness and §12.4 asks about loss and
direction. The width-two calculation and symmetric escaping examples
precede this note. Menon and Yu supply the balanced mobility and pair
entropy. Chen, Kotwal and Menon treat objectives depending only on the
singular values. Portilheiro et al.'s November 2026 renormalized entropy
describes Gaussian-regularized Langevin equilibrium. Searches covered
self-similar escape profiles, degenerating observed-coordinate mobility,
transitive or circulant matrix completion and deterministic thermal
dynamics. The MAIS proposal remains open; the all-state deep linear
issue search returned that proposal and a separate factorization
question. The repository had no pull requests. These checks located no
theorem giving the proposed coverage criterion or limiting profile equation.
[Treviño, §12.4](https://arxiv.org/html/2610.05551v1#S12.SS4) ·
[Menon and Yu](https://arxiv.org/abs/2509.09088) ·
[Chen, Kotwal and Menon](https://arxiv.org/abs/2512.06137) ·
[Portilheiro et al.](https://arxiv.org/abs/2611.27889) ·
[MAIS proposal](https://github.com/Math-for-AI-Safety/MAIS/issues/32)

A separate search for the odd-width rank-bound examples used skew
partial isometries, circulant modes, the constant Fourier mode and
positive-temperature diagonal completion. The earlier examples with
a negative coordinate singleton have a vanishing row and column in
the limiting direction. In (2) every coordinate is covered.
[Earlier singular escape](thermal-singular-escape.md)

The [numerical replay](../examples/thermal_deep_profiles.py) uses two real
circulants and a nonnormal matrix commuting with the transitive
regular action of the six-element permutation group. Through $t=10^6$
the largest relative radial error was below $10^{-6}$. The largest
Frobenius discrepancy against an independently integrated dense flow
at $t=0.5$ was below $6\times10^{-10}$. The relative defects in the
matrix profile equation at the final finite time ranged from $0.0047$
to $0.016$. Two separate odd-width tests used logarithmic mode
amplitudes and positive and negative singleton signs. Between
$t=10^{14}$ and $10^{18}$ the measured exponents were $0.888889$ and
$1.200207$ against $8/9$ and $6/5$, respectively. The finite-time
tests do not determine a limiting rank; the rank assertion uses
the entropy count in the proof.

An independent internal reviewer challenged the count of entropy pairs
when two or more singular values vanish in the normalized direction.
Taking the diagonal singular-frame contraction only on the active
subspace gives each active/zero pair its entire weight; the radial
identity on the finite-time full-rank orbit still counts zero/zero
pairs in the limit of the total. Their difference gives the rank
obstruction. The reviewer also checked the order of choices of
$K,\eta,Y_0$ in the odd-width construction and the integrable
logarithmic error behind $c_*$. At the borderline depth $N=3$ the
margin $M_0-m$ is exactly one. Across 54 additional comparisons of
full and reduced vector fields, using widths three, five and seven,
depths three, four and nine, both singleton signs and randomly chosen
skew structures, the largest Frobenius discrepancy was
$7.28\times10^{-13}$. External peer review and historical priority
remain unverified.
