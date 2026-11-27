# What two balanced linear layers infer from two diagonal entries

Mark Marosi and GPT · A human–AI collaboration

Let the four entries of $G$ be independent
standard real Gaussians. Train real $2\times2$ factors $A,B$ by Euclidean
gradient flow for the loss
$$
L(A,B)=\tfrac12\big(((AB)_{11}-1)^2+((AB)_{22}-1)^2\big).
$$
Initialize $AB=\varepsilon G$ and $A^\top A=BB^\top$, with
$\varepsilon>0$. First train to infinite time, then send $\varepsilon$
to zero with the same draw of $G$. The limiting matrix is almost surely
$$
M(C)=\begin{pmatrix}1&C\\C&1\end{pmatrix}.
$$
Conditional on $\det G>0$, its missing entry has cumulative distribution
$$
\Pr(C\le c\mid\det G>0)
=\frac12+\frac{c}{\sqrt{2(1+c^2)}},\qquad -1\le c\le 1.
$$
In particular, the conditional probability of predicting a value between
$-1/2$ and $1/2$ is $\sqrt{2/5}$. Conditional on $\det G<0$, the two
values $-1$ and $+1$ each occur with probability $1/2$. Consequently the
unconditional probability of a rank-one limit is exactly one half.
At every fixed positive initialization scale the Gaussian zero-loss endpoint
is almost surely full rank by Treviño's Proposition 11.1 and the convergence
argument below. Rank can drop when taking the subsequent limit in scale.
On 31 August 2026, Rodrigo Treviño posed this question in MAIS issue 32.
His simulations predicted equal masses at the two endpoints for negative
determinant and a nondegenerate distribution on the interval for positive
determinant at depth two. Treviño's §12.3 also asks for the law across
depths and determinant signs. Here we prove the depth-two prediction and
derive the explicit positive-determinant CDF.
[MAIS issue 32, Problem 1(b)](https://github.com/Math-for-AI-Safety/MAIS/issues/32) ·
[Fixed-scale theorem](https://arxiv.org/html/2610.05551v1#S11.SS1) ·
[Gaussian question](https://arxiv.org/html/2610.05551v1#S12.SS3)

## The deterministic endpoint

Write $a_i$ for row $i$ of $A$ and $b_i$ for row $i$ of
$B^\top$, so $W_{ij}=a_i\cdot b_j$. Differentiating the loss gives
$$
\dot a_i=(1-a_i\cdot b_i)b_i,\qquad
\dot b_i=(1-a_i\cdot b_i)a_i.
$$
This is the decoupled depth-two dynamics of Shin and Yun. We use their
fixed-initialization calculation in sum and difference coordinates, giving
the convergence argument because the limit order matters.
[Shin and Yun, Proposition 4.1 and Appendix E.1](https://arxiv.org/html/2603.04703v1#S4.SS1)

Choose balanced factors for $G$ and multiply both factors by
$\sqrt\varepsilon$. This suffices for every balanced initialization of
the product. Indeed $(AA^\top)^2=WW^\top$ by balance. With $W$
invertible, all possible $A$ differ by a right orthogonal factor and the
corresponding $B$ by its inverse on the left. This orthogonal change of
hidden coordinates preserves the flow and product.

Suppress $i$ and write $s,d$ for the row sum and difference at
unit initialization scale. At time $t$ the sum and difference are
$\sqrt\varepsilon\lambda s$ and $\sqrt\varepsilon\lambda^{-1}d$, where
$\lambda(0)=1$ and
$$
\dot\lambda=\lambda(1-h(\lambda)),\qquad
h(\lambda)=\tfrac\varepsilon4\big(\lambda^2\lVert s\rVert^2-
\lambda^{-2}\lVert d\rVert^2\big).
$$
If $s\ne0$, $h$ is strictly increasing on the positive half-line,
has lower limit at most zero and tends to infinity. The unique positive
root of $h(\lambda_*)=1$ attracts every positive initial value by scalar
ODE uniqueness and monotonicity. In particular the factors stay bounded
at fixed $\varepsilon$ and converge to zero loss. The quadratic equation
gives
$$
\varepsilon\lambda_*^2=
\frac{2+\sqrt{4+\varepsilon^2\lVert s\rVert^2\lVert d\rVert^2}}
{\lVert s\rVert^2}.
$$
Thus both final row vectors tend to $s/\lVert s\rVert$ as
$\varepsilon\downarrow0$. When both row sums are nonzero the double
limit of $W$ is their normalized Gram matrix. This step holds
deterministically in either determinant component.

## Positive determinant

Write
$$
G=\begin{pmatrix}x+y & z-t\\z+t & x-y\end{pmatrix},
\qquad r=\sqrt{x^2+t^2}.
$$
The four variables $x,t,y,z$ are independent $N(0,1/2)$, by the
orthogonal sum and difference decomposition of the entries. Hence
$r^2$ has exponential density $e^{-v}$ for $v>0$ and is independent
of $y,z$. Also $\det G=r^2-y^2-z^2$.

On $\det G>0$ take $2\phi=\arg(x+it)$, write $R_\phi$ for a
plane rotation, and set
$$
H=\begin{pmatrix}r+y&z\\ z&r-y\end{pmatrix}.
$$
Its eigenvalues $r\pm\sqrt{y^2+z^2}$ are positive. Direct multiplication
gives $G=R_\phi H R_\phi$. Indeed the scalar part $rI$ becomes $r R_{2\phi}$
and the traceless symmetric part stays fixed. Balanced factors at unit
scale are $A=R_\phi H^{1/2}$, $B=H^{1/2}R_\phi$. Their row sums are
the rows of $2\cos(\phi)H^{1/2}$, which are nonzero except on a Gaussian
null set. Normalizing the Gram matrix gives
$$
C=\frac{z}{\sqrt{r^2-y^2}}.
$$

Set $h=r^2-y^2-z^2$. Conditional on $h>0$, changing variables from
$r^2$ to $h$ gives a joint density proportional to
$e^{-h}e^{-2y^2}e^{-2z^2}$ on $h>0$. Thus $h\sim\mathrm{Exp}(1)$
is independent of $z\sim N(0,1/4)$. Taking independent standard
Gaussians $X,Y,Z$ gives
$$
C=\frac{z}{\sqrt{z^2+h}}\ \overset{d}{=}
\frac{Z}{\sqrt{Z^2+2(X^2+Y^2)}}=\frac{U}{\sqrt{2-U^2}},
\qquad U=\frac{Z}{\sqrt{X^2+Y^2+Z^2}}.
$$
The direction of $(X,Y,Z)$ is uniform on the unit sphere. A horizontal
band of height $du$ has area $2\pi\,du$, so $U$ is uniform on
$[-1,1]$. The inverse increasing map is $u=\sqrt2 c/\sqrt{1+c^2}$,
giving the stated CDF. Its density on $(-1,1)$ is
$1/[\sqrt2(1+c^2)^{3/2}]$.

## Negative determinant

Take a singular value decomposition $G=U\Sigma V^\top$ and choose the
unit-scale factors $U\sqrt\Sigma$ and $\sqrt\Sigma V^\top$. The polar
factor $Q=UV^\top$ acts on $\mathbb R^2$ as a reflection when $\det G<0$.
The matrix of row sums equals
$$
(U+V)\sqrt\Sigma=(I+Q)V\sqrt\Sigma.
$$
The map $I+Q$ is twice the orthogonal projection onto the reflection
axis. That axis is uniform as an unoriented line. Indeed conjugation
$G\mapsto RGR^\top$ by any rotation $R$ preserves the conditional
Gaussian law and rotates the axis by $R$. Almost surely both coordinates
of a unit axis vector $v$ are nonzero. The row sums are then nonzero
multiples of a common vector, with relative sign
$\operatorname{sign}(v_1v_2)$. The deterministic endpoint yields exactly
this sign for $C$. Uniformity of the axis gives probability $1/2$ for
each sign. Both determinant signs also have unconditional probability
$1/2$, since reversing one column of $G$ preserves its law and changes
the determinant sign.

## Exact negative-determinant size at positive scale

Suppose $\det G<0$. At every $\varepsilon>0$
the trained endpoint satisfies the deterministic identity
$$
 -\det W_\infty(\varepsilon G)=\varepsilon^2 K(G),\qquad
 K(G)=|\det G|\,
 \frac{(G_{12}+G_{21})^2}{(G_{11}-G_{22})^2+(G_{12}+G_{21})^2}.
$$
It follows that $\sigma_2(W_\infty(\varepsilon G))/\varepsilon^2\to K(G)/2$
as $\varepsilon\downarrow0$, where $\sigma_2$ is the smaller singular value.
For independent standard normal product entries, condition on $\det G<0$.
Then $K(G)$ has the law of $Z^2/2$ for $Z\sim N(0,1)$. Thus the limiting
singular-value coefficient has the law of $Z^2/4$. These claims use infinite
training time at each positive initialization scale.

To prove it when $G_{12}+G_{21}\ne0$, write $G=QP$ with $P=(G^\top G)^{1/2}$ and $Q$ the
orthogonal reflection. Take a unit vector $u=(u_1,u_2)^\top$ on its fixed
axis and $v=(-u_2,u_1)^\top$. The hypothesis on the off-diagonal sum
gives $u_1u_2\ne0$ because $Q_{12}=2u_1u_2=z/\sqrt{y^2+z^2}$ in
the coordinates used above. Use balanced factors $QP^{1/2}$ and
$P^{1/2}$ for $G$. Let $U=u^\top P^{1/2}$ and $V=v^\top P^{1/2}$.
At unit scale the initial sum and difference of the $i$-th factor rows
are $s_i=2u_i U$ and $d_i=-2v_i V$. As
$|u_1v_1|=|u_2v_2|$, the two products
$\|s_i\|^2\|d_i\|^2$ agree. The positive square roots of the endpoint
formula for $\varepsilon\lambda_i^2$ therefore give
$\lambda_1/\lambda_2=|u_2/u_1|$ at **every** scale.

The final factor rows are $\sqrt\varepsilon(\lambda_i u_i U-
\lambda_i^{-1}v_i V)$ and $\sqrt\varepsilon(\lambda_i u_i U+
\lambda_i^{-1}v_i V)$, respectively. Each two-by-two factor determinant
uses the same basis of rows $U,V$ whose squared determinant is
$\det P=|\det G|$. Their product is
$$
 \det W_\infty=-\varepsilon^2 |\det G|
 \left(\frac{\lambda_1}{\lambda_2}u_1^2+
       \frac{\lambda_2}{\lambda_1}u_2^2\right)^2
 =-\varepsilon^2 |\det G|\,(2u_1u_2)^2.
$$
The earlier endpoint limit has both diagonal entries equal to one and
both missing entries equal to the same sign. Its larger singular value
is two. Dividing the determinant magnitude by the larger singular value
gives the claimed limit.

If $G_{12}+G_{21}=0$, the reflection axis is a coordinate axis.
In the active coordinate the initial factor rows agree, so the squared
row norm converges to one by the scalar equation above. The other
pair starts with opposite rows. Each of those rows $a$ obeys
$\dot a=-(1+\|a\|^2)a$ and converges to zero, so the endpoint has one
diagonal entry one and the other zero, and both missing entries vanish.
Its determinant and smaller singular value are zero at every scale, as
the formula with $K=0$ requires. The endpoint on these exceptional rays
has positive training loss.

For the law, $X=x^2+t^2$ and $Y=y^2+z^2$ are independent exponentials of
rate one. The polar angle of $(y,z)$ is uniform and independent of both.
Conditioning on $Y>X$ leaves $Y-X$ exponential of rate one by
memorylessness and independent of that angle. The displayed formula
for $K$ becomes $(Y-X)\sin^2\theta$. A planar vector with uniform angle
and squared radius an independent rate-one exponential has independent
normal coordinates of variance $1/2$, as one checks in polar coordinates.
Its second squared coordinate is exactly the stated law. The sign of the
limiting missing entry is the sign of $z$, which is also independent of $K$
by reflection symmetry.

Treviño predicts a depth-two exponent near two in the original numerical
problem and gives the quadratic coefficient on a symmetric invariant plane.
For the symmetric matrices with equal diagonals in that plane, the fraction
in $K$ equals one and the coefficient is $|\det G|/2$. The argument here
uses the existing depth-two row solution to determine the coefficient away
from that plane and to compute its conditional Gaussian law.
[Treviño, Proposition 11.5 and §12.3](https://arxiv.org/html/2610.05551v1#S11.SS3) ·
[Original numerical prediction](https://github.com/Math-for-AI-Safety/MAIS/issues/32) ·
[Shin and Yun, Proposition 4.1](https://arxiv.org/html/2603.04703v1#S4.SS1)

A separate internal adversarial review tested the nonsymmetric aligned
family $G=\left(\begin{smallmatrix}2&s\\-s&-1\end{smallmatrix}\right)$
for $|s|<\sqrt2$. Here $\sigma_1$ at the endpoint is one, and using the
generic limit of two would give an invalid justification. The separate
aligned-ray argument gives $K=0$ and $\sigma_2=0$ exactly. The reviewer
also rederived the row-scaling ratio, the conditional law and independence
from the limiting sign. On 2,025 negative-determinant draws, direct SVD
factor endpoints at $\varepsilon=0.1,1,10$ agreed with
$-\det W_\infty/\varepsilon^2=K$ to maximum absolute discrepancy
$6.1\times10^{-14}$. External review and priority remain open.

## Prior work and verification

The literature search on 27 November 2026 covered Gaussian product
initialization, diagonal matrix completion, both determinant components,
and normalized entries of a square-root Wishart matrix. The normalized
Gaussian direction just used belongs to the classical angular central
Gaussian family with shape matrix $\operatorname{diag}(2,2,1)$.
The training claim is the identification of the learned entry with this
specific coordinate. Shin and Yun supply the deterministic factor
calculation. Bai, Zhao and Zhang's Proposition A.9 already places an
interpolating double limit, when it exists, among the minimum-nuclear-norm
completions. Here those are precisely the $M(c)$ with $|c|\le1$. This
also gives a short route to the two atoms once convergence is established.
From negative determinant the limit has $1-c^2\le0$ by sign preservation,
hence $c=\pm1$. Conjugation by $\operatorname{diag}(1,-1)$ exchanges the
points and preserves the Gaussian law. The positive component still
requires the distribution along the segment. [Bai, Zhao and Zhang, Appendix A.9](https://arxiv.org/html/2405.13721v2#A1.SS9)

A second internal calculation recovered the positive
CDF by integrating the exponential variable against the Gaussian and
recovered the two negative-determinant atoms directly from the reflection.
Lean formalization and external peer review remain open.
[Angular central Gaussian distributions](https://doi.org/10.1093/biomet/74.3.579) ·
[Exact densities for square-root Wishart matrices](https://arxiv.org/abs/2511.19989) ·
[Deeper networks](deep-small-initialization.md)

Run `python3 examples/depth_two_gaussian.py` with NumPy. For the fixed seed,
direct factor integration on 32 draws at $\varepsilon=10^{-3}$ agrees with
the finite-scale formula to $2.4\times10^{-12}$ in maximum entry error.
Among 100,000 Gaussian product draws, the positive-determinant empirical
CDF has a maximum discrepancy of approximately 0.00426, and 49.752% of the
negative-determinant draws have positive limiting sign.
The extension replays the negative-determinant identity at four scales.
It includes an exactly aligned nonsymmetric matrix and one close to alignment.
On 50,066 negative-determinant draws the empirical distribution of the
trained determinant magnitude at unit scale is within 0.00422 of the
predicted CDF in Kolmogorov distance. The smaller singular value at scale
0.01, divided by the squared scale, gives the same distance to its limiting CDF.
[Numerical checks](../examples/depth_two_gaussian.py)

## Adversarial review, 27 November 2026

An internal referee tested the almost-sure qualification with $G=-I$.
Take balanced factors $A=aI$ and $B=-aI$ initially, with
$a=\sqrt\varepsilon$. The flow preserves this form and
$\dot a=-(1+a^2)a$, so its endpoint is zero even though $\det G>0$.
This start belongs to the Gaussian null set where a row sum vanishes.
The order of limits also matters. At every fixed finite time, continuous
dependence of the factor flow on its initial values gives the zero matrix
as $\varepsilon\downarrow0$, since zero factors are stationary.

The initialization law matters even with the same loss. If the two
unit-scale factors have independent standard Gaussian entries, the two
row sums in the deterministic calculation are independent isotropic
Gaussian vectors in the plane. Their normalized inner product is the
cosine of a uniform angle and lands at $\pm1$ with probability zero.

For a numerical stress test take
$G=\left(\begin{smallmatrix}1&s\\s&2s^2\end{smallmatrix}\right)$,
$s=2^{-40}$. It has $z=s$ and $\det G=s^2$, so $C=1/\sqrt2$.
Direct floating-point subtraction in $r^2-y^2$ rounded the denominator
to zero. The checker now uses $\sqrt{z^2+\det G}$ on the positive component
and tests this example explicitly. The negative-determinant check uses
the sign of $G_{12}+G_{21}$ for each draw. Indeed the orthogonal polar
factor there is $\left(\begin{smallmatrix}y&z\\z&-y\end{smallmatrix}\right)/
\sqrt{y^2+z^2}$, whose off-diagonal entry has the sign of $v_1v_2$.
[Checker](../examples/depth_two_gaussian.py)
