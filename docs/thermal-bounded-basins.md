# Which balanced linear networks escape at fixed temperature?

Mark Marosi and GPT · A human–AI collaboration

Let an invertible real square matrix $W$ evolve by balanced depth-two
linear-network gradient flow for
$F(W)=\frac12\sum_i(W_{ii}-1)^2-\beta^{-1}S_2(W)$ at fixed inverse
temperature $\beta>0$. We use the sum normalization of the product
mobility. Write $d\ge3$ for the width, $m=d-1$, and
$$
 c=\frac{1}{2\beta},\qquad \beta_* = \frac{m^2}{3m+1}.
$$

**The bounded basin.** Every invertible start exists for all forward time.
Its trajectory is bounded exactly when the orthogonal polar factor of the
starting matrix is diagonal. Equivalently, $W(0)=D H$ for a diagonal sign
matrix $D$ and a symmetric positive definite matrix $H$. Every other start
has $\|W(t)\|_F\to\infty$. Thus almost every invertible start escapes.

**All finite limits.** In each bounded basin $D H$ all starts approach the
same diagonal matrix. If $D$ has exactly one negative sign and
$\beta\ge\beta_*$, the limit has zero at that position and a common
positive entry $a$ elsewhere, where $a>1$ solves
$a(a-1)=c(m+1)/2$. In every other case the limit is invertible with
sign matrix $D$. Its positive magnitudes $s_i$ are the unique solution of
$$ s_i-D_{ii}=c\sum_{j\ne i}(s_i+s_j)^{-1}.$$
Consequently there are $2^d$ full-rank equilibria for $\beta<\beta_*$
and $2^d-d$ for $\beta\ge\beta_*$. Each is a hyperbolic saddle with
$d(d-1)/2$ unstable directions. The singular limits occur already for
diagonal initial matrices.

**Other depths and widths.** For every integer depth and width at least
two the same initial-polar-factor test decides boundedness. The
greater-depth assertion is a corollary of Treviño's hyperbolicity and
bounded convergence theorems. The width-two depth-two case uses the
separate classification on the positive and negative determinant components.
The threshold, counts and Morse indices stated above apply at depth two
and width at least three.

Treviño obtained the full-rank critical point count and generic escape
in the sense of unbounded supremum for depths greater than two. His
§12.5 asks about the finite-temperature depth-two problem, including a
possible transition at the rank boundary. Our result gives the bounded
basins and all finite limits at this depth. At depth two the [generic spectrum and direction theorem](thermal-generic-spectrum.md) gives the limiting loss and all singular speeds. Width two
has critical manifolds and its own explicit solution.
[Treviño, §12.5](https://arxiv.org/html/2610.05551v1#S12.SS5) ·
[Width two](thermal-fixed-two.md)

## Existence, compact limits and their possible ranks

Write $P=\operatorname{diag}(W_{ii}-1)$, $R=(W^TW)^{1/2}$ and
$L=(WW^T)^{1/2}$. Use $A_W(Y)=LY+YR$ and $\dot W=-A_W\nabla F$.
For $W=U\operatorname{diag}(s_i)V^T$ in an ordinary SVD, put
$$
 \kappa_i=c\sum_{j\ne i}\frac1{s_i+s_j}.
$$
The depth-two entropy satisfies $S_2=\tfrac12\sum_{i<j}\log(s_i+s_j)$
up to an immaterial constant, so
$\beta^{-1}\nabla S_2=U\operatorname{diag}(\kappa_i)V^T$.
All expressions extend across repeated positive singular values.
[Menon and Yu](https://arxiv.org/abs/2509.09088) ·
[Chen, Kotwal and Menon](https://arxiv.org/abs/2512.06137)

For $J=\sum_i s_i$ the gradient is the orthogonal polar factor and
$A_W\nabla J=2W$. Homogeneity of the pair sums gives
$$
 J'=\binom d2/\beta-2\sum_i W_{ii}(W_{ii}-1)
 \le \binom d2/\beta+d/2.
$$
Thus $W$ and $P$ stay bounded on finite time intervals. Every simple
singular value satisfies
$(\log s_i)'=2(\kappa_i-u_i^TPv_i)$. At a repeated singular value,
any instantaneous rate uses a matched singular pair in its repeated
subspace, with the same scalar $\kappa_i$. This follows by restricting
the symmetric part of $U^T\dot W V$ to the repeated subspace. In particular
$s_{\min}'\ge-2\|P\|_{\mathrm{op}}s_{\min}$ almost everywhere.
The smallest singular value stays positive on finite intervals.
Continuation of the smooth vector field now proves forward completeness.

The balanced-layer lift of this product flow is Euclidean gradient flow
of a differentiable definable function on the open invertible tuples.
A finite liminf of the product norm gives a finite liminf of the tuple
norm, since the squared tuple norm is $2J$. Proposition 6.3(i) of Do,
Jentzen and Kuckuck then implies a finite limit of the tuple and hence
of the product. Otherwise the product norm tends to infinity. We use
this prior theorem through the previously verified lift. A bounded
limit cannot have two zero singular values, because one logarithmic
pair sum would diverge to minus infinity while the other terms are
bounded above, contradicting decreasing $F$.
[Euclidean gradient theorem](https://arxiv.org/pdf/2610.29211v1#page=79) ·
[Balanced lift](thermal-global-escape.md#euclidean-lift)

## Interior equilibria and the transition

Put $W=QH$ in its right polar decomposition. At a full-rank critical
point $P=U\operatorname{diag}(\kappa_i)V^T$, whose polar factor is
$Q$. Since $P$ is invertible and diagonal, $Q=D$ is a diagonal sign
matrix. The positive matrices $H$ and $|P|$ are simultaneously
diagonalizable. For $i\ne j$,
$$
 \kappa_i-\kappa_j
 =-c(s_i-s_j)\sum_{k\ne i,j}\frac1{(s_i+s_k)(s_j+s_k)}.                 \tag{1}
$$
For $d\ge3$ the sum is strictly positive, so on each repeated eigenspace
of $|P|$ the matrix $H$ is scalar. It follows that $H$ is diagonal.
This is Treviño's polar-factor argument with the depth-two derivative
in place of the higher-depth strict ordering. A finite full-rank limit
is an equilibrium by continuity of the vector field.
[Treviño, §6](https://arxiv.org/html/2610.05551v1#S6)

For $D_{ii}=\epsilon_i$ minimize on the closed nonnegative orthant
$$
 \Phi_\epsilon(s)=\tfrac12\sum_i(s_i-\epsilon_i)^2
                  -c\sum_{i<j}\log(s_i+s_j),
$$
taking value $+\infty$ when two coordinates vanish. The function is
coercive, lower semicontinuous and strongly convex. Its unique minimizer
has equal magnitudes within each sign class. No positive sign can
vanish, since the inward derivative there is $-1-c\sum_{j\ne i}1/s_j<0$.
If there are at least two negative signs, their common magnitude cannot
vanish either. With precisely one negative sign, the unique minimizer on
its zero face has all other entries equal to $a>1$ and
$a(a-1)=c(m+1)/2$. The inward derivative is $1-cm/a$. Convexity,
including at equality, puts the minimizer on that face exactly when
$c m\le a$, equivalently $\beta\ge m^2/(3m+1)$. This gives the stated
counts and equations.

On diagonal variations the Hessian of $F$ is positive definite. For each
off-diagonal coordinate pair its entropy contribution has two modes.
After signing the rows by $D$, the coefficient of the symmetric mode in
$\beta^{-1}S_2$ has the sign of
$(\kappa_i-\kappa_j)/(s_i-s_j)$, which is negative by (1), with its
continuous negative value at equality. The skew mode has coefficient
$(\kappa_i+\kappa_j)/(s_i+s_j)>0$. The data loss is constant on these
off-diagonal variations. The spectral Hessian formula and the positive
mobility thus give one stable and one unstable direction per unordered
pair. This transfers Treviño's index calculation to every surviving
depth-two equilibrium. [Spectral Hessian and linearization, §7](https://arxiv.org/html/2610.05551v1#S7)

## A finite corank-one limit has a prescribed null coordinate

Suppose $W\to W_*$ of rank $d-1$. The null right and left singular lines
are then simple, and the dyad $u_0v_0^T$ for the least singular value
has a limit determined by the determinant component. To see why, the
active partial polar factors converge by the spectral gap separating
the positive singular values from zero. Every subsequential limit of the
full orthogonal polar factor must complete this fixed isometry on the
active subspace. Exactly one of its two possible completions has the
prescribed determinant. This also gives convergence of the null dyad.
Write $u_0,v_0$ for any unit pair with that limiting dyad and $P_*$ for
the limiting diagonal residual. In the formulas below, $s_0=0$ denotes
the boundary value and indices $j>0$ refer to the active singular values.

The limiting entropy gradient exists on the approached side. Indeed
the active coefficients agree on repeated singular-value groups and
all pair sums stay positive. The velocity therefore has a limit, which
must be zero since $W(t)$ converges. In a limiting singular frame the
mobility multiplies entry $ij$ by $s_i+s_j$. Every entry except $00$
has positive multiplier. Consequently
$$
 P_*v_j=\kappa_j u_j,\quad P_*^Tu_j=\kappa_j v_j\quad(j>0),\qquad
 P_*v_0=\lambda u_0,\quad P_*^Tu_0=\lambda v_0,
$$
where $\lambda=u_0^TP_*v_0$. On the orbit the simple least singular
value satisfies $(\log s_0)'=2(\kappa_0-u_0(t)^TP(t)v_0(t))$.
This derivative has a limit. It cannot be strictly positive if $s_0\to0$,
so $\lambda\ge\kappa_0$. Formula (1) still gives
$\kappa_0>\kappa_j$ for every active $j$. Therefore $\lambda$ is the
simple largest singular value of the diagonal matrix $P_*$. Both null
lines are the same coordinate axis. At that coordinate $W_*$ vanishes
and $P_*=-1$, giving $\lambda=1$ and opposite signs for the two null
vectors.

The active polar argument from the interior now applies on the
orthogonal coordinate complement, using (1) in the full dimension.
The active part of $W_*$ is diagonal. A negative active entry would
give $\kappa_j=1+s_j>1$, which contradicts $1\ge\kappa_0>\kappa_j$.
For each positive active entry $s_j-1=\kappa_j$. By (1) all such $s_j$
are equal. Their equation gives exactly the value $a$ above, and
$\kappa_0=cm/a\le1$ gives exactly $\beta\ge\beta_*$. The limiting polar
factor is $+1$ on every active coordinate and $-1$ on the null coordinate.
This proof excludes nondiagonal boundary limits, even if an active
singular value is repeated.

## The orthogonal polar factor decides the entire basin

Fix a diagonal sign matrix $D$, put $X=DW$ and denote the right polar
decomposition of $X$ by $X=QH$. The row sign change transforms the
targets to $\epsilon_i=D_{ii}$. Let $G=\operatorname{diag}(X_{ii}-\epsilon_i)$.
It is symmetric. The loss part of $Q^T\dot X$ is
$-H Q^TG-Q^TG H$, while its entropy part is symmetric because
$\nabla S_2$ uses the singular frames of $X$. Taking the difference of
$Q^T\dot X$ and its transpose gives
$$
 \Omega H+H\Omega=-(H K+K H),\qquad
 \Omega=Q^T\dot Q,\quad K=Q^TG-GQ.
$$
Since $H$ is positive definite the Sylvester equation has the unique
solution $\Omega=-K$. Thus, in physical time,
$$
                       \dot Q=QGQ-G.                                      \tag{2}
$$

If $W$ has a finite limit, choose $D$ to be its limiting polar factor
as classified above. Then $Q\to I$. In the interior limit the diagonal
entries of $G$ tend to strictly positive $\kappa_i$. At a rank-deficient
limit they tend to $a-1$ on the active coordinates and to one on the
null coordinate. Thus eventually $G$ is positive definite. With
$T=\operatorname{tr}(I-Q)\ge0$, equation (2) gives
$$
                 T'=\sum_i G_{ii}\big(1-(Q^2)_{ii}\big)\ge0
$$
because $Q^2$ is orthogonal. Since $T\to0$, $T$ must already vanish on
this tail. An orthogonal matrix has trace $d$ only at the identity.
The constant solution $Q=I$ to (2) is unique, including backwards along
the given continuous $G(t)$. Hence $Q(0)=I$.

Conversely take $W(0)=DH_0$ with $H_0$ positive definite. Equation (2)
keeps $X=DW$ positive definite symmetric. Its operator norm is bounded by
the trace and its Frobenius norm by the same trace. The quadratic loss
along this slice controls $(\operatorname{tr}X-\sum_i\epsilon_i)^2/(2d)$
by Cauchy–Schwarz. Entropy grows at most logarithmically in
$\operatorname{tr}X$ by the pair-sum formula. Thus decreasing $F$ bounds
the trace and the full trajectory. The finite-limit classification then
forces its unique stated endpoint, since the initial polar factor is fixed.
The union of the $2^d$ signed symmetric positive definite slices has
measure zero in dimension $d^2$. This proves the basin and escape claims.

## The bounded basins at all depths

At depth two and width two the earlier classification says that a
positive-determinant start is bounded precisely when symmetric. Such
an invertible symmetric matrix is positive or negative definite. On the
negative-determinant component boundedness means $W_{12}=-W_{21}$.
This forces the two diagonal entries to have opposite signs because
$W_{11}W_{22}+W_{12}^2<0$. Signing each row by its diagonal sign gives a
symmetric matrix with positive first diagonal entry and positive
determinant, hence a positive definite matrix. Conversely each of the
signed positive definite slices satisfies the condition in its component.
[Width-two classification](thermal-fixed-two.md)

Let $N>2$ and $d\ge2$. After signing the rows of $W$ by $D$, the
diagonal loss has targets $D_{ii}$ and is invariant under transposition.
The entropy is likewise invariant, and transposition interchanges
summands in the balanced mobility. Consequently the symmetric matrices
are invariant. The positive definite component stays positive definite at
every finite time by Treviño's full-rank forward completeness. Coercivity
on this slice follows from the same trace bound as at depth two:
each entropy pair is bounded above by a constant plus
$(1-1/N)\log\operatorname{tr}H$ for large trace. Thus every orbit in
$D\operatorname{Sym}^{++}_d$ is bounded. By Treviño's Theorem 1.1
it converges to the unique equilibrium $W_D$ in its sign chamber:
all bounded orbits converge to full-rank diagonal equilibria, and the
polar factor on this slice is fixed.
[Higher-depth input](https://arxiv.org/html/2610.05551v1#S1.SS1)

Conversely, the restriction to this smooth slice has a hyperbolic sink
at $W_D$. In the signed coordinates its tangent consists of symmetric
matrices. Treviño's Hessian calculation is positive on diagonal
variations and on every symmetric off-diagonal pair, and the restricted
mobility is positive definite. Hence a neighborhood within the slice
stays local and converges to $W_D$. It lies in the ambient local stable
manifold, which Treviño shows has exactly the dimension of the slice,
$d(d+1)/2$. The inclusion of this neighborhood is between smooth
manifolds of equal dimension and its derivative is injective. It
therefore contains a relative neighborhood of $W_D$ in the local
stable manifold. Any orbit converging to $W_D$ eventually enters this
neighborhood. Backward uniqueness and signed-transpose symmetry imply
that its initial matrix also lies in the slice: symmetry persists
backwards and invertibility prevents any change of inertia. This
identifies the entire global stable set. Unbounded orbits tend to
infinity by the balanced-layer convergence result used above.
[Treviño, §§7–10](https://arxiv.org/html/2610.05551v1#S7) ·
[No-return result](thermal-global-escape.md)

## Prior work and scope

Treviño §12.5 explicitly isolates the finite-temperature depth-two
problem. His proof anticipates the possibility of a temperature-dependent
boundary transition, and supplies the polar equilibrium argument and
spectral Hessian computation at higher depth. The entropy and the
definable-gradient convergence theorem are prior inputs. Searches on
27 November 2026 also checked the exact sign-chamber threshold, exceptional
polar basins, earlier versions of the primary papers, and the original
MAIS issue and project pull requests in all states. No earlier depth-two
classification with these hypotheses was located. Historical priority
and external peer review remain unconfirmed.
[Treviño's original problem](https://github.com/Math-for-AI-Safety/MAIS/issues/32) ·
[Treviño's paper](https://arxiv.org/abs/2610.05551)

## Numerical checks and adversarial review

The numerical check compared sixty finite-difference polar derivatives
with (2) at widths three through seven, including repeated singular
values and both determinant components; the largest error was
$2.6\times10^{-9}$. It integrated the one-negative diagonal family
below, at and above its threshold for widths three, four and six.
At equality the largest remaining entry error at time 4,000 was
$8.6\times10^{-5}$. For a nondiagonal width-four start on a signed
positive definite slice the endpoint velocity norm was below
$7\times10^{-14}$ at time 120. Adding 0.2 to one unobserved entry
of the same initial matrix gave Frobenius norms 4.64, 38.05 and
168.82 at times 2, 10 and 40. The basins are established by the
written proof. [Numerical replay](../examples/thermal_bounded_basins.py)

Two independent internal reviewers challenged the passage through a
corank-one limit, especially when active singular values coincide.
The active partial polar is unique. The determinant component fixes
its remaining orientation, and equality of coefficients in a repeated
group makes the limiting entropy gradient unique. The strict ordering
in (1) singles out one null coordinate even at the critical temperature.
The reviewers also rederived (2), checked both determinant sectors,
and verified that the convergence theorem allows a limit on the
boundary of the open domain.

A separate check of the greater-depth corollary challenged whether the
invariant signed symmetric slice could share a tangent space with the
stable manifold while missing other convergent starts. Treviño's signed
Hessian is positive on the whole tangent space of this slice, including
at repeated singular values. The restricted equilibrium is a hyperbolic
sink. A neighborhood in the slice therefore lies in the local stable
manifold and is open there by equality of dimensions. Every trajectory
converging to that equilibrium enters this neighborhood. Uniqueness
propagates signed symmetry backwards, and invertibility preserves
positive definiteness. This proves the claimed equality of stable sets.
The checker above tests the depth-two formulas.
[Treviño, Theorem 7.3 and Lemma 10.2](https://arxiv.org/html/2610.05551v1#S7)
