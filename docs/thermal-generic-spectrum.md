# Generic depth-two training learns the diagonal and selects an orthogonal direction

Mark Marosi and GPT · A human–AI collaboration

Train a balanced square linear network of depth two on the diagonal entries,
with all observed targets equal to one. Use fixed inverse temperature
$\beta>0$, the Menon–Yu fiber entropy $S_2$ and the sum normalization of
the mobility. Write $W(0)=Q_0H_0$ for the right polar decomposition of
an invertible starting product, $s_1,\ldots,s_d$ for its time-dependent
singular values, and $J=\sum_j s_j$ for its nuclear norm.

**Result.** For almost every starting matrix at each width $d\ge3$, in
either determinant component,
$$
 W_{ii}(t)=1+o(t^{-1}),\qquad
 W(t)/t\longrightarrow v Q_*,\qquad v=\frac{d-1}{2\beta}.
 \tag{1}
$$
Here $Q_*$ is an orthogonal matrix with zero diagonal. Thus the training
loss is $o(t^{-2})$, every singular value grows at the same linear speed
$v$, and the condition number tends to one. The initial polar factor
alone determines $Q_*$. In width three, a standard real Gaussian starting
product selects uniformly among the sixteen signed permutation matrices
with zero diagonal. The depth-two width-two behavior has a separate
formula and its two singular-value speeds can differ.

For a sign vector $e\in\{-1,1\}^d$ put $D_e=\operatorname{diag}(e)$ and
$$
 p_e(Q)=2^{-d}\det(I+D_eQ),\qquad
 \mathcal S(Q)=\{e:p_e(Q)>0\}.
$$
In fact every $s_j(t)/t\to v$ **if and only if**
$0\in\operatorname{conv}\mathcal S(Q_0)$ for $d\ge3$. For the explicit
direction in (1) it suffices that all sign vectors with
$\det D_e=\det Q_0$ belong to $\mathcal S(Q_0)$, an open dense full-measure
condition. With those hypotheses the following strictly convex function has
a unique minimizer $z_*$:
$$
 f(z)=\log\sum_e p_e(Q_0)\exp(-e\cdot z).
$$
Let $C_z$ and $S_z$ be the diagonal matrices of coordinatewise hyperbolic
cosines and sines. The objective can also be evaluated as
$f(z)=\log\det(C_z-S_zQ_0)$: multilinearity of the determinant in its rows
gives precisely the displayed exponential sum. Then
$$
 Q_*=(C_{z_*}Q_0-S_{z_*})(C_{z_*}-S_{z_*}Q_0)^{-1}.               \tag{2}
$$
This answers the generic loss and direction questions for depth two in
this diagonal-observation model. In greater depths, the generic wider
loss question remains open. Exceptional wider starts can have limiting
loss one half at every depth.
[Treviño, §§12.4–12.5](https://arxiv.org/html/2610.05551v1#S12.SS4) ·
[Width-two depth-two classification](thermal-fixed-two.md) ·
[Exceptional singular escape](thermal-singular-escape.md)

## Each observed coordinate has its own damping equation

Lift the product to balanced square factors $W=UV^T$ with
$U^TU=V^TV$. For example, an SVD $W=B\Sigma L^T$ gives
$U=B\sqrt\Sigma$ and $V=L\sqrt\Sigma$ at time zero. At any later time a
common right orthogonal change of the two factors gives the same SVD
representation. Write $r_i=W_{ii}-1$, $P=\operatorname{diag}(r_i)$ and let
$C(t)$ be the symmetric matrix in the common right factor coordinates with
eigenvalues
$$
 \kappa_j=\frac1{2\beta}\sum_{k\ne j}(s_j+s_k)^{-1}.
$$
In the singular basis of $U^TU$ its diagonal entries are precisely these
$\kappa_j$, in the same order as the eigenvalues $s_j$. Differentiating
the entropy $S_2=\tfrac12\sum_{j<k}\log(s_j+s_k)$ in an SVD gives the
Euclidean layer equations
$$
 U'=-PV+UC,qquad V'=-PU+VC.
$$
Indeed multiplying the entropy gradient in the product by $V$ gives
$UC$ after including $\beta^{-1}$, and transposing and multiplying by
$U$ gives $VC$. Balance is conserved. The full-rank flow exists for
every finite time. We use the earlier elementary bound from the nuclear
norm derivative
$$
 J'= A-2\sum_i(1+r_i)r_i,\qquad A=\binom d2/\beta,qquad
 J(t)\le J(0)+(A+d/2)t.                                            \tag{3}
$$
[Entropy formula](https://arxiv.org/abs/2509.09088) ·
[Completeness and identity (3)](thermal-bounded-basins.md#existence-compact-limits-and-their-possible-ranks)

For row vectors $u_i,v_i$ of the factors put
$a_i=\|u_i+v_i\|^2/4$ and $b_i=\|u_i-v_i\|^2/4$.
Then $W_{ii}=a_i-b_i$, and each nonzero sum or difference stays
nonzero by the layer equations. Call the row *mixed* when both are
nonzero initially. Equivalently $Q_0$ sends the coordinate vector
$e_i$ to neither $e_i$ nor $-e_i$, since $U=Q V$ with $V$ invertible.
On a mixed row the scalar data terms cancel in the derivative
$$
 (\log(a_i b_i))'\ge4\lambda_{\min}(C)
 \ge\frac{2(d-1)}{\beta J}.
$$
Here $s_j+s_k\le J$. Thus $2(a_i+b_i)\ge c_i(1+t)^\eta$ for a fixed
$\eta>0$ by (3). Taking the diagonal of the product equation gives
$$
 r_i'=-2(a_i+b_i)r_i+(2UCV^T)_{ii}.                              \tag{4}
$$
The forcing has magnitude at most $(d-1)/\beta$, since its singular
values are $2s_j\kappa_j$. In particular a mixed row satisfies
$r_i=O(t^{-\eta})$. For this comparison first bound the scalar
solution using its eventually positive damping. On $[t/2,t]$ the
damping is then uniformly at least a positive constant times
$t^\eta$. Variation of constants bounds the surviving initial term
exponentially and the forced term by a constant times $t^{-\eta}$.

This rowwise result holds for every width $d\ge2$ and requires only
that the specified row be mixed. If all rows are mixed, integrate (3)
to obtain, for some $0<\delta<1$,
$$
                         J=At+O(t^{1-\delta}).                        \tag{5}
$$
In particular the loss tends to zero in this potentially larger class
of starts. Unmixed rows occur on a null set in each determinant sector:
the conditions $Qe_i=\pm e_i$ constrain one point on a sphere, and the
polar decomposition has smooth coordinates $Q,H$.

## Sign weights and a lower bound on the product of singular values

For an orthogonal $Q$, eigenvalues of $D_eQ$ are unit conjugate pairs
and real signs. Thus $p_e\ge0$ and opposite determinant parity forces
$p_e=0$. By multilinearity,
$\det(I+D_e Q)=\sum_I\det Q_{I,I}\prod_{i\in I}e_i$, including the
empty minor 1. Summing over signs gives
$$
                   \sum_e p_e(Q)=1,\qquad
                   \sum_e p_e(Q)e_i=Q_{ii}.                          \tag{6}
$$
This is an explicit convex representation inside the classical parity
polytope for rotation diagonals. [Horn, 1954](https://www.convexoptimization.com/TOOLS/AHorn.pdf) ·
[Saunderson, Parrilo and Willsky](https://arxiv.org/abs/1403.4914)

If an initial polar coordinate is fixed up to sign, $Q_{ii}=\pm1$,
so every supported sign has that same coordinate by (6). The convex
hull hypothesis consequently implies all rows are mixed and (5) holds.

Let $z_i(t)=\int_0^t r_i(u)\,du$ and let $M'=MC$, $M(0)=I$. The row
equations integrate to
$$
 U+D_eV=\operatorname{diag}(\exp(-e_i z_i))(U(0)+D_eV(0))M .
 \tag{7}
$$
Also $U+D_eV=(Q+D_e)V$, whose absolute determinant is at most
$2^d|\det V|=2^d(\prod_j s_j)^{1/2}$. Take logarithms of absolute
determinants in (7) for supported signs. Choose any probability weights
on the initial support with $\sum_e w_e e=0$, possible by the hull
hypothesis. Averaging cancels the integrated residuals exactly. Since
$(\log\det M)'=\operatorname{tr}C$, this gives a fixed constant $c_0$
such that
$$
 \log\prod_j s_j(t)\ge c_0+2\int_0^t\operatorname{tr}C(u)\,du.
 \tag{8}
$$
The reciprocal mean inequality on the $\binom d2$ pair sums gives
$$
 2\operatorname{tr}C=\frac2\beta\sum_{j<k}\frac1{s_j+s_k}
            \ge\frac{dA}{J}.                                       \tag{9}
$$
By (5), $1/J-1/(At)=O(t^{-1-\delta})$. Equations (8)–(9) now imply
$\prod_j s_j(t)\ge c t^d$ for all sufficiently large $t$. As every
$s_j\le J=O(t)$, each is also bounded below by a positive multiple of
$t$. The integrable error in (5) matters here: a mere limit $J/t\to A$
would allow an uncontrolled logarithmic correction in (8).

## Equality of all speeds

Let $g(t)=t(2\operatorname{tr}C-dA/J)$. It is nonnegative. The upper
bound $\log\prod s_j\le d\log t+O(1)$ and (8)–(9) show
$\int_1^\infty g(t)\,dt/t<\infty$. By the lower singular-value bound,
$2(a_i+b_i)=(UU^T+VV^T)_{ii}\ge2s_{\min}\gtrsim t$. Equation (4)
therefore gives $r_i=O(1/t)$. In the product equation
$$ W'=-UU^TP-PVV^T+2UCV^T $$
every term is bounded. Each ordered singular value is Lipschitz in
physical time on this tail. Hence $s_j/t$ is Lipschitz in $\log t$.
The expression $g$ is a smooth function of these ratios on a compact
positive range, so it is uniformly continuous in that time coordinate.
A nonnegative uniformly continuous integrable function tends to zero:
otherwise disjoint intervals of fixed minimum width would supply an
infinite integral.

Every subsequential limit of $(s_1/t,\ldots,s_d/t)$ now attains equality
in (9). All pair sums must agree. For $d\ge3$ this makes every singular
speed equal, and (5) fixes it at $v=A/d$. Consequently
$W/t-vQ(t)\to0$ in operator norm and $Q_{ii}(t)\to0$ by (4).
Moreover $2s_j\kappa_j\to(d-1)/(2\beta)$ for each $j$, so
$2UCV^T-vQ(t)\to0$. The forcing in (4) has diagonal tending to zero.
The same $[t/2,t]$ comparison gives $r_i=o(1/t)$.

Conversely, if all $s_j(t)/t\to v$, decreasing free energy bounds
$|W_{ii}-1|=O(1+\sqrt{\log(1+t)})$ using the logarithmic entropy formula.
Thus $Q_{ii}(t)\to0$. Identity (7) shows the supported signs are the
same at every finite time. By (6), the vector of diagonal entries always
belongs to their closed convex hull, which must therefore contain zero.
This proves necessity as well as sufficiency.

## Computing the limiting direction

Generically every sign of the correct parity has positive weight.
For each $D_e$ of that parity the analytic determinant on the connected
polar component is nonzero at $Q=D_e$. Its zero set is null with empty
interior. There are finitely many such determinants. For $d\ge3$ the
uniform distribution on that parity class has mean zero and covariance
the identity, by sign symmetry. Its convex hull has zero in its
interior and spans the full dimension.

Taking determinants in (7) and normalizing by their sum gives the exact
transport formula
$$
 p_e(Q(t))=p_e(Q_0)\exp(-e\cdot z(t))/\exp(f(z(t))).
$$
Consequently $\nabla f(z(t))=-\operatorname{diag}Q(t)\to0$.
In the generic case the Hessian of $f$ is the positive definite
covariance of its supported signs with these strictly positive tilted
weights. Also $f(z)\ge c|z|-C_0$ for some $c>0$ because zero is interior.
Convexity yields $z\cdot\nabla f(z)\ge f(z)-f(0)$, so $z(t)$ is bounded
and must converge to the unique minimizer $z_*$. Adding and subtracting
the two row transports $U+V$ and $U-V$ in (7) gives
$$
 Q(t)=(C_{z(t)}Q_0-S_{z(t)})(C_{z(t)}-S_{z(t)}Q_0)^{-1}.
$$
The denominator is invertible for finite real $z$, since
$\|C_z^{-1}S_z Q_0\|_{\rm op}<1$. This proves (1)–(2). In particular
the spectrum of the initial positive factor $H_0$ does not enter the
formula. The same argument for (2) works whenever zero is in the
ordinary interior of the supported-sign convex hull.

The boundary of the hull can actually occur. In dimension four take
the rank-two skew matrix $B_{ij}=j-i$ and $Q_0=(I-B)(I+B)^{-1}$.
For the negative index set $S$ of $e$, multiplication by $I+B$ in
the determinant gives $p_e(Q_0)=\det B_{S,S}/\det(I+B)$.
The supported signs are all-plus and the six signs with exactly
two minus entries. The latter six average to zero and lie on the
face $\sum_i e_i=0$. Every finite tilt keeps positive weight on the
all-plus sign, so the tilted mean cannot be zero. Thus the equal-speed
theorem applies even though $f$ has no finite minimizer; in fact
$|z(t)|\to\infty$ since its gradient still tends to zero.

In three dimensions there are four supported signs in the generic case,
the vertices of a tetrahedron. The unique weights of mean zero are all
$1/4$. Thus no numerical minimization is needed at that width:
$z_*=\tfrac14\sum_{e\in\mathcal S(Q_0)}e\log p_e(Q_0)$.
Indeed (6) at the minimizer gives
$e\cdot z_*=\log p_e(Q_0)+\text{constant}$, and averaging after
multiplication by $e$ gives the formula.

A zero-diagonal orthogonal matrix in three dimensions is a signed
three-cycle. Orthogonality forces the two entries in each shared column
of two distinct row supports to have zero product. Thus each column and
each row has precisely one nonzero entry. There are two derangements
and eight sign choices. Conjugation by coordinate permutations and by
diagonal sign matrices is a symmetry of the loss and the flow. In
a fixed determinant component the former interchange the cycles, and
the latter realize all four sign patterns of the prescribed product
on any cycle. A standard Gaussian matrix is invariant under these
actions and equally likely in either determinant sector. This gives
probability $1/16$ for each signed cycle.

## Scope and prior work

Treviño proved higher-depth generic unboundedness and asked for the
limiting loss, ranks and signs; §12.5 singles out finite-temperature
depth two. The fixed-temperature width-two solution and the bounded-basin
test precede this note. The present proof uses the two-layer factor
equations and can treat all widths at that depth. Horn's parity polytope
and convex scaling of group orbits are established topics. Our use of
the determinant transport and the integrated entropy inequality links
this convex calculation to the asymptotic physical training dynamics.
Searches on 27 November 2026 covered these formulations, current primary
papers and their revisions, and the MAIS issue and all-state submissions.
External peer review and historical priority remain unconfirmed.
[Wider questions, §§12.4–12.5](https://arxiv.org/html/2610.05551v1#S12.SS4) · [Earlier width-two proposal](https://github.com/Math-for-AI-Safety/MAIS/issues/32) ·
[Bounded basins](thermal-bounded-basins.md) · [Convex optimization on group orbits](https://arxiv.org/abs/1910.12375)

## Numerical comparison

We integrated six full-product trajectories in widths three through five
through $t=10^{26}$ using invertibly rescaled variables at relative
tolerances $10^{-8}$ and $5\times10^{-10}$. These included both
determinant signs, two positive factors at the same initial polar
matrix, and a width-four example with only four supported signs. At times $0.2$
and $2$ an independent integration in physical coordinates agreed
within $3.5\times10^{-9}$ in Frobenius norm. At seven checkpoints from
$10^2$ to $10^{26}$ the relative error in $W/t$ compared with $vQ_*$
decreased on all six trajectories. At the final time the largest such
error was 2.97%, and the largest relative singular-speed error was
0.812%. The slower generic width-four trajectory still had direction
error 6.58% at $10^{14}$. The largest discrepancy between the two
tolerances in the normalized product, integrated residual and scaled
residual variables was below $4\times10^{-9}$. Late observed residuals
were read from their scaled variables to avoid subtracting nearly equal
numbers. These finite-time tests illustrate the convergence proved above.

## Independent checks

An independent internal reviewer tested the determinant budget in (8).
A small relative error in nuclear-norm growth could accumulate in its
logarithmic integral. The polynomial residual estimate from (4) makes
the difference of reciprocals integrable and gives a uniform positive
lower linear bound on the least singular value. The reviewer also
checked both determinant sectors, a convex-hull boundary where some
weights in the certificate vanish, the time change in the equality
argument, and the sign of the tilted weights that select the direction.
The identity-covariance argument and the equal-speed conclusion require
at least three coordinates. [Numerical replay](../examples/thermal_generic_spectrum.py)

A second independent reviewer checked this boundary example, including the
distinction between the convex certificate for equal speeds and the
interior hypothesis for a finite minimizing vector. That review also
checked the right-hand matrix transport without assuming that its values
at different times commute, and the symmetry argument for all sixteen
width-three directions.
