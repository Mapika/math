# The exact asymptotic direction-flip threshold in tournaments

**STATUS: NEW (unconfirmed).** Computer-assisted proof of Chen–Lin Problem 6.2. [Printable manuscript](TournamentFlipThreshold.pdf)

For a path with $k$ arcs, let $f(k)$ be the largest integer $m\in[0,k]$ such that every orientation with fewer than $m$ direction changes has homomorphism density at most $2^{-k}$ in every finite nonempty tournament. Then
\[
\lim_{k\to\infty} f(k)/k=\frac12-\frac{2}{\pi^2}.
\]
Chen and Lin ask for the liminf in Problem 6.2 and establish a lower bound of $1/1665$. Ma and Zhang established existence of the limit. We prove matching liminf and limsup bounds directly. [Chen–Lin, §§2,6](https://arxiv.org/html/2609.14655v1) · [Ma–Zhang](https://zenodo.org/records/24485687)

## Reduction to two transfer operators

Let $W$ be a tournamenton on the unit interval with Lebesgue measure, $J$ the orthogonal projection onto constants in real $L^2$, $B=2W-J$ its skew-adjoint signed integral operator, and $a=4/\pi^2$. Use $\|B\|^2\le a$ from Grzesik, Il’kovič, Kielak and Kráľ in the normalization of Chen–Lin Theorem 2.7. Put $v=B1$, $d=\|v\|^2$. The bound $d\le1/3$ follows because among three independent sampled vertices at most one is a source, giving $3\int (W1)^2\le1$ and $d=4\int(W1)^2-1$. In a regular tournamenton $d=0$ every factor $J\pm B$ fixes $1$. Assume $d>0$.

The closed spans $E$ of the even powers of $B$ applied to $1$ and $O$ of the odd powers are orthogonal, since an odd power of $B$ is skew-adjoint. Their direct sum contains $1$ and is invariant under all path transfers. In this decomposition $B$ has lower-left block $T:E\to O$ and upper-right block $-T^*$. Write $Z=T^*T\le aI$ and $T1=v$. Read the arc signs $x_i$ in transfer order. After step $i$, multiply the odd component by $x_i$ and retain the even component. The transformed transfer between successive steps is
\[
D_t=\begin{pmatrix}J & tT^*\\T&0\end{pmatrix},\qquad t=-x_i x_{i-1}.
\]
The first step may use $D_{-1}$ because the initial odd component vanishes. A $k$-arc path with $r$ flips therefore uses $r$ copies of $D_{+1}$ and $k-r$ copies of $D_{-1}$. Its normalized density $2^kt(P,W)$ is the mean of the final even component.

## A common quadratic form

Define
\[
 p=\frac2{1+a},\quad q=\frac2{1-a},\quad
 h=\frac{1-pd}{a},\quad g=\frac{1-d-d^2}{a},\quad
 M=\begin{pmatrix} I&-gJT^*\\-gTJ&hI\end{pmatrix}.
\]
The certificate below gives $h-g^2d>0$ throughout $0\le d\le1/3$, so $M$ is positive definite. Set
\[
 \lambda_- = 1-pd+(pd)^2/2-(pd)^3/6,\qquad
 \lambda_+ = 1+qd+(qd)^2/2.
\]
We show $D_t^* M D_t\le\lambda_t M$ for both signs. The Taylor remainder then yields $\lambda_-\le e^{-pd}$ and $\lambda_+\le e^{qd}$.

Enlarge the even space to $\widetilde E=E\oplus O$ and define
\[
 \widetilde T=[T,\ (aI-TT^*)^{1/2}]:\widetilde E\to O.
\]
Embed $1$ as $(1,0)$ in the enlarged even space and take $\widetilde J$ to be the projection onto it. Now $\widetilde T\widetilde T^*=aI$, hence $P=\widetilde T^*\widetilde T/a$ is an orthogonal projection. The enlarged metric given by the same formula coincides with $M\oplus I$ after reordering coordinates, since $\widetilde T1=v$. The original $D_t$ is the compression of its enlargement to $E\oplus O$ by a projection contractive for that metric. It suffices to prove the enlarged inequality.

The span of $1,P1$ in the even space and of $v$ in the odd space gives a reducing three-dimensional subspace for the enlarged transfers and metric. Indeed $\widetilde T P1=v$, $\widetilde T^*v=aP1$, and $\|P1\|^2=\langle1,P1\rangle=d/a\in(0,1)$. On its orthogonal complement $J=0$ and the metric is $I\oplus hI$. There the two required scalar inequalities are $\lambda_t\ge ha$ and $\lambda_t h\ge a$. The first follows directly from the formulas, since $0<pd<1$. The second is one of the certified principal minors below.

Use even orthonormal coordinates with first vector $1$ and second vector parallel to $P1-(d/a)1$, and use $v/\sqrt d$ on the odd line. In these coordinates put $u=\sqrt d$, $w=\sqrt{a-d}$. The three-dimensional matrices are
\[
 D_t=\begin{pmatrix}1&0&tu\\0&0&tw\\u&w&0\end{pmatrix},
 \qquad M=\begin{pmatrix}1&0&-gu\\0&1&0\\-gu&0&h\end{pmatrix}.
\]

## Exact sign certificate

For $\lambda=\lambda_t$, the diagonal entries of $\lambda M-D_t^*MD_t$ are
\[
 X=\lambda-1+(2g-h)d,\quad Y=\lambda-h(a-d),\quad V=\lambda h-a .
\]
Its off-diagonal entries in positions $12,13,23$ are $Huw,Ku,Lw$, where $H=g-h$, $K=-\lambda g-t+tgd$ and $L=tgd$. Reading coordinates in reverse order, the leading minors are
\[
 V,\qquad YV-L^2(a-d),\qquad
 XYV+2HKL d(a-d)-XL^2(a-d)-YK^2d-VH^2d(a-d).
\]
Each is strictly positive at $d>0$. The [exact polynomial certificate](tournament_flip_exact.py) verifies all the signs on the larger rational rectangle $4052/10000\le a\le4054/10000$, $0\le d\le1/3$. The interval contains $4/\pi^2$ by $3.14159<\pi<3.14160$.

For reproducibility, the table gives the positive denominators to multiply into the expressions, the power of $d$ to divide out, and the resulting polynomial bidegrees in $(a,d)$.

| Expression | Positive denominator | Power of $d$ | Bidegree |
|---|---|---:|---|
| $h-g^2d$ | $a^2(1+a)$ | 0 | (2,5) |
| $V_-$ | $3a(1+a)^4$ | 0 | (6,4) |
| Second minor, $-$ | $9a^2(1+a)^7$ | 1 | (9,6) |
| Determinant, $-$ | $27a^3(1+a)^{10}$ | 3 | (13,11) |
| $V_+$ | $a(1-a)^2(1+a)$ | 0 | (5,3) |
| Second minor, $+$ | $a^2(1-a)^4(1+a)^2$ | 1 | (8,6) |
| Determinant, $+$ | $a^3(1-a)^6(1+a)^2$ | 3 | (11,8) |

For each polynomial of bidegree $(m,n)$ substitute
\[
 a=(4052+4054x)/(10000(1+x)),\qquad d=y/(3(1+y))
\]
and multiply by $[10000(1+x)]^m[3(1+y)]^n$. Every coefficient of the full rectangular array of this integer polynomial is strictly positive, including all edge and corner coefficients. This proves positivity even on the closed rectangle by homogenizing in each variable. The verifier computes the coefficients by the binomial theorem. Run `python3 search/Misc/tournament_flip_exact.py` from the repository root with SymPy installed. Sylvester's criterion now proves the asserted transfer bounds.

## The lower endpoint

The initial vector $(1,0)$ has $M$-norm one. Completing the square in the odd component shows that extracting the even mean costs a factor at most $(1-g^2d/h)^{-1/2}$ in that norm. Its logarithm is at most $C d$ for one constant $C$ independent of the host. Indeed $h-g^2d$ has positive minimum on the closed variance interval, and the quotient of this log factor by $d$ has a finite limit at zero. Multiplying the squared-norm bounds therefore gives
\[
  2^k t(P,W)\le\exp\left(Cd+\tfrac d2[-p(k-r)+qr]\right).
\]
Since $p/(p+q)=(1-a)/2$, for every $\eta>0$ the exponent is nonpositive uniformly in $0\le d\le1/3$ as soon as $r/k\le (1-a)/2-\eta$ and $k$ is sufficiently large. For finite loopless tournaments the equal-block realization with diagonal blocks filled by $1/2$ only increases path densities. This proves the claimed liminf lower bound under the source's quantifiers.

## The matching upper endpoint

On the unit circle take the skew kernel $B_0(x,y)=b\,\mathrm{sgn}\sin(2\pi(y-x))$ with $0<b<1$, and perturb by $\epsilon D(x,y)=\epsilon(v(x)-v(y))$, $v(x)=\sqrt2\cos(2\pi x)$. For $\epsilon$ sufficiently small this is an admissible signed kernel. It satisfies $B_01=0$, $D1=v$, and $B_0^2v=-zv$ with $z=4b^2/\pi^2$. At each fixed path length the coefficient of $\epsilon^2$ in the normalized density is
\[
 \sum_{s=1}^{\lfloor k/2\rfloor}(-1)^s z^{s-1}\sum_{i=1}^{k-2s+1}\prod_{j=i}^{i+2s-1}x_j .
\]
In the expansion over $J$ and $B_0+\epsilon D$, odd selected runs vanish. Each even run contributes $(-1)^s\epsilon^2(z^{s-1}+O_k(\epsilon))$, so at quadratic order there is just one run. Choose a directed prefix occupying proportion $1-\theta$ and an alternating suffix occupying proportion $\theta$. Dividing by $k$ and applying dominated convergence to the absolutely summable geometric weights gives the limiting coefficient $-(1-\theta)/(1+z)+\theta/(1-z)$. For $\theta>(1-a)/2$ choose $b<1$ so close to one that this is positive. For every sufficiently large $k$ choose $\epsilon$ after fixing $k$ to obtain strict excess with $\theta k+O(1)$ flips. Sampling a sufficiently large finite tournament from this kernel preserves strict excess in expectation even counting just injective images. Thus $\limsup f(k)/k\le (1-a)/2$.


## Verification and provenance

Two independent internal reviewers checked the full argument against Problem 6.2. They reconstructed the slack matrices in rational coordinates. One verified all 486 polynomial coefficients independently, and the other used rational Taylor bounds on variance subintervals. The Python checker above verifies the polynomial step on its whole rectangle.

The [Lean certificate](TournamentFlipMetric.lean) gives a second verification of the scalar inequalities, using a different bounding argument. From the repository root, run `lake env lean search/Misc/TournamentFlipMetric.lean`. The theorem `TournamentFlipMetric.spectral_minors_pos` checks the metric pivot and both triples of minors at the exact value of the spectral constant. `TournamentFlipMetric.complement_rates` checks the remaining rate inequalities. `TournamentFlipMetric.spectral_transfer_le` checks both three-dimensional energy inequalities for every real vector. Their axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. The paper supplies the operator reduction, upper construction and limiting argument. The full theorem has not been formalized in Lean or externally peer-reviewed.
