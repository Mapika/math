# Predicting the direction and detecting slow convergence at depth two

Mark Marosi and GPT · A human–AI collaboration

Consider a balanced square network with two linear layers, trained on diagonal
ones with the Menon–Yu fiber entropy at fixed inverse temperature $\beta>0$.
Use the sum normalization of the mobility. Let $W(0)=QH$ be any invertible
initial product of width $d\ge3$, with $Q$ orthogonal and $H$ positive definite.
Write $s_j(t)$ for its singular values and $v=(d-1)/(2\beta)$.

**Result.** All the speeds $s_j(t)/t$ tend to $v$ exactly when the $2d$
labeled rows of $I+Q$ and $I-Q$ can be partitioned into two bases of
$\mathbb R^d$. This gives a polynomial number of rank tests and short
certificates for both outcomes. In every case that passes, the entire
matrix $W(t)/t$ tends to $vQ_*$, where the formula below recovers the
zero-diagonal orthogonal matrix $Q_*$ from $Q$ alone. Some initial
conditions pass the test and have arbitrarily slow convergence in the
following precise sense. On every proper boundary face specified below,
for every $a>0$,
$$
        t^a\max_j |s_j(t)/t-v|\ \longrightarrow\ \infty.
        \tag{1}
$$
The rescaled product has the same lower bound on its error in operator
norm. The observed diagonal nevertheless satisfies $W_{ii}(t)-1=o(1/t)$.
Width four already realizes this phenomenon with rational initial data.

## A certificate from the two layers

For $e\in\{-1,1\}^d$ put $D_e=\operatorname{diag}(e)$,
$p_e=2^{-d}\det(I+D_eQ)$, and let $P$ be the convex hull of signs with
$p_e>0$. These weights are nonnegative and sum to one. Our earlier
physical-time theorem proves that the speeds tend to $v$ exactly when
$0\in P$. In that case, writing $Q(t)$ for the right polar factor and
$r_i=W_{ii}-1$, it proves
$$
 \|W(t)/t-vQ(t)\|_{\rm op}\to0,\qquad
 \operatorname{diag}Q(t)\to0,\qquad r_i(t)=o(1/t).
 \tag{2}
$$
[Depth-two speed theorem and determinant transport](thermal-generic-spectrum.md)

Let $L_\pm=(I\pm Q)/2$. For a supported sign $e$, choosing row $i$ of
$L_{e_i}$ gives a basis with determinant $p_e$. If $0\in P$, choose
probability weights on these bases for which the mean of $e$ is zero.
Each of the $2d$ labeled rows is then selected with probability $1/2$.
For every subset $T$ of labels, a basis contains at most
$\operatorname{rank}(T)$ rows of $T$. Taking expectations gives
$|T|\le2\operatorname{rank}(T)$. Edmonds' matroid partition theorem now
partitions all $2d$ rows into two independent sets. Each must have size
$d$. His algorithm supplies a polynomial-time rank-oracle test. A
successful certificate lists the two bases. A certificate of failure
lists a subset $T$ violating the rank inequality.
[Edmonds, 1965](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p67_A1b.pdf)

Conversely, take any such pair of bases $B,B^c$ of the stacked matrix
$L=[L_+;L_-]$. For real $z\in\mathbb R^d$, multiply row $i$ of $L_+$
by $\exp(-z_i)$ and row $i$ of $L_-$ by $\exp(z_i)$. Call the two
blocks $X,Y$. Their sum is $K=C_z-S_zQ$, where $C_z,S_z$ have the
coordinatewise hyperbolic cosines and sines on their diagonals.
Since $X^TY+Y^TX=L_+^TL_-+L_-^TL_+=0$, Cauchy–Binet gives
$$
 (\det K)^2=\det(X^TX+Y^TY)
 \ \ge\ 2|\det L_B\,\det L_{B^c}|>0.
$$
Indeed the row scales in the product of the two complementary minors
cancel. By multilinearity $\det K=\sum_e p_e\exp(-e\cdot z)$. If
$0\notin P$, strict separation gives a ray along which this sum tends
to zero, a contradiction. The two bases may each use both labels of a
coordinate. Requiring each to use exactly one would already fail at
generic odd widths, where antipodal signs have opposite determinant parity.

If balanced invertible layers $W(0)=UV^T$ are supplied, $U=QV$ and
$(I\pm Q)V=V\pm U$. Right multiplication by $V$ preserves every
row rank, so the test also works directly on the two layers. With
rational $Q$ or rational balanced layers the rank decisions use exact
rational arithmetic. The rank-oracle count refers to these inputs.

## Recovering the limiting orthogonal matrix

Assume $0\in P$. Let $F$ be the smallest face of $P$ containing zero,
$\mathcal T$ the supported signs in $F$, and $E$ their linear span.
On $E$, minimize
$$
 f_F(x)=\log\sum_{e\in\mathcal T}p_e\exp(-e\cdot x).
$$
Write $x_*$ for its unique minimizer and $w_e$ for the normalized
weights $p_e\exp(-e\cdot x_*)$ on $\mathcal T$, extended by zero to
all other signs. Choose any $b\in\mathcal T$ and set
$A=(I-D_bQ)(I+D_bQ)^{-1}$. This real skew-symmetric matrix gives the
signs needed to distinguish initial matrices having identical principal
minors. For $i<j$ let $b^{ij}$ be $b$ with signs $i,j$ reversed. Form
the skew-symmetric matrix $A_*$ with upper entries
$$
 (A_*)_{ij}=\operatorname{sgn}(A_{ij})\sqrt{w_{b^{ij}}/w_b}.
$$
Then
$$
          Q_* = D_b(I-A_*)(I+A_*)^{-1}.                       \tag{3}
$$
Only the endpoint formula here uses the face weights. The preceding
polynomial certificate decides the speed condition without enumerating them.

To prove (3), write $z_i(t)=\int_0^t r_i(u)\,du$. The exact two-layer
transport gives the weights of $Q(t)$ as
$$
 p_e(t)=\frac{p_e\exp(-e\cdot z(t))}
               {\sum_h p_h\exp(-h\cdot z(t))},
 \qquad \sum_e e\,p_e(t)=\operatorname{diag}Q(t).
 \tag{4}
$$
When $F$ is proper, choose an exposing vector $n$ with $n\cdot e=0$
on $F$ and $n\cdot e>0$ on the remaining supported signs. By (2)
their total outside weight tends to zero. For $F=P$ there is no
outside weight. Conditional on $\mathcal T$, the weights depend only
on the projection $x(t)$ of $z(t)$ onto $E$. Their mean tends to zero
by (2) and (4), so $\nabla f_F(x(t))\to0$. Since $0$ lies in the
relative interior of $F$, $f_F(x)\ge c\|x\|-C$ on $E$ for some
$c>0$, and its Hessian is positive definite on $E$. The latter is the
covariance of the supported signs, whose affine span is $E$. Convexity
gives $x\cdot\nabla f_F(x)\ge f_F(x)-f_F(0)$, implying boundedness
of $x(t)$ and convergence to $x_*$. Thus every $p_e(t)\to w_e$.
This face description of a finite exponential family is classical.
[Fienberg, Rinaldo and Zhou](https://arxiv.org/abs/0901.0026) ·
[Rauh, Kahle and Ay](https://arxiv.org/abs/0906.5462)

The chart at $b$ exists at every finite time since $p_b(t)>0$.
For $S=D_bQ(t)$ and $A(t)=(I-S)(I+S)^{-1}$, a sign flip on a set
$J$ has weight ratio $\det A(t)_{J,J}$. To see this, multiply
$I+D_{\rm flip}S$ on the right by $(I+S)^{-1}$, with
$D_{\rm flip}$ minus on $J$ and plus elsewhere. Its rows come from
$A(t)$ on $J$ and from the identity on the complement. For
$J=\{i,j\}$ the ratio is $A_{ij}(t)^2$. Also
$A(t)=(V(t)-D_bU(t))(V(t)+D_bU(t))^{-1}$ in balanced layer
coordinates. The layer equations multiply the numerator rows by
$\exp(b_i z_i(t))$ and denominator rows by $\exp(-b_i z_i(t))$,
and apply the same invertible right multiplier to both. Therefore
$A(t)=\operatorname{diag}(\exp(b_i z_i))\,A\,
\operatorname{diag}(\exp(b_i z_i))$. Each entry keeps its original
sign. The weight limits now give $A(t)\to A_*$. The matrix $I+A_*$
is invertible by skew-symmetry, proving (3) and the endpoint claim.
Principal Pfaffians are classical coordinates on the spinor variety.
[Rincón](https://arxiv.org/abs/1004.4950)

## Why the convergence can be slower than every power

Suppose $F$ is proper and fix any supported $e$ outside $F$.
Since $r_i=o(1/t)$, each integrated residual satisfies
$z_i(t)=o(\log t)$. Equation (4) implies for every $a>0$
$$
        p_e(t)\ge p_e\exp(-2\sqrt d\,\|z(t)\|),
        \qquad t^a p_e(t)\to\infty .
$$
On the other hand $p_e(t)\to0$. With the same exposing vector $n$,
$$
 n\cdot\operatorname{diag}Q(t)\ge(n\cdot e)p_e(t).
$$
The diagonal of $W(t)/t$ is $O(1/t)$. By the polar decomposition,
$\|W(t)/t-vQ(t)\|_{\rm op}=\max_j|s_j(t)/t-v|$. Taking the diagonal
and pairing with $n$ bounds this error below by a positive constant
times $p_e(t)$ minus $O(1/t)$. Since $t\,p_e(t)\to\infty$, this
proves (1). The same lower bound applies to
$\|W(t)/t-vQ_*\|_{\rm op}$ by the singular-value perturbation inequality.
Equation (4) also shows that $e\cdot z(t)\to+\infty$ for every
supported outside sign: divide its vanishing weight by that of $b$,
using boundedness of $b\cdot z(t)$. Thus signed accumulated training
errors can diverge even while the instantaneous squared loss is $o(t^{-2})$.

In width four take $B_{ij}=j-i$ and $Q=(I-B)(I+B)^{-1}$. Its
supported signs are all-plus and the six signs with two minus entries.
The latter form the minimal face containing zero. Their initial weights
are proportional to $(j-i)^2$ for a negative pair $ij$. At zero
conditional mean, complementary pairs have equal weights: subtract
two incidence sums of $1/2$ or use the three independent antipodal
directions of this face. The products of weights on complementary
pairs are proportional, by (4), to their initial products. The limiting
weights on $12,34$ are $1/16$ each, on $13,24$ are $4/16$ each, and on
$14,23$ are $3/16$ each. The chart $b=(-1,-1,1,1)$ gives
$$
 Q_*=\frac12
 \begin{pmatrix}
 0&-\sqrt3&0&1\\
 -\sqrt3&0&-1&0\\
 0&-1&0&-\sqrt3\\
 1&0&-\sqrt3&0
 \end{pmatrix}.
$$
This example works for every initial positive polar factor $H$.
The all-plus weight vanishes, so $\sum_i z_i(t)\to+\infty$.

## Scope and prior work

Treviño asked about loss and direction at infinity. The physical
speed and residual estimates in (2) precede this note. Matroid
partition, torus orbit polytopes, exponential-family closures and
principal-Pfaffian coordinates also precede it. The two-base
criterion connects those static tools to physical singular speeds,
and the proper-face bound concerns physical training time. Searches
on 27 November 2026 covered these formulations and the original
issue and all-state pull requests. Historical priority and external
peer review remain unconfirmed.
[Treviño, §§12.4–12.5](https://arxiv.org/html/2610.05551v1#S12.SS4) ·
[Original question](https://github.com/Math-for-AI-Safety/MAIS/issues/32)

An independent internal reviewer challenged the complementary-basis argument
and the possibility that signed terms could cancel the boundary lower bound.
The two squared minors in Cauchy–Binet require only complementarity. The
exposing functional is nonnegative on every supported sign, so the outside
term survives at every sufficiently late time. The reviewer also recovered
the displayed width-four endpoint by exact arithmetic. The certificate
checker compares against independent rank verification, exact sign-hull
feasibility and brute-force partitions; it also tests two width-25 inputs.
The endpoint replay checks all surviving charts in widths four and six.
On the two width-four trajectories, the relative operator-norm direction
errors at physical time $10^{26}$ were 28.5% and 26.2%, while the relative
singular-speed errors were 2.01% and 1.75%. These are finite-time checks;
(1) is the analytic rate obstruction.
[Exact certificates](../examples/thermal_polar_certificates.py) ·
[Endpoint reconstruction and training replay](../examples/thermal_polar_endpoints.py)
