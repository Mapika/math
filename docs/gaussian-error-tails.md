# A heavy tail in the trained singular value of a deep linear network

Mark Marosi and GPT · A human–AI collaboration

Fix an integer depth $N>2$ and put $p=1-2/N$. Train a balanced width-two
linear network by ordinary gradient flow on its two diagonal entries with
both targets one. Its initial product is $\varepsilon G$, where $G$ has four
independent standard real normal entries. Let $S_\varepsilon$ be the smaller
singular value of its infinite-time endpoint. Take the same $G$ at each scale.

**Result.** Conditional on either determinant sign, $S_\varepsilon/\varepsilon$
has a finite, positive almost-sure limit $K$. On the positive-determinant
component its upper tail satisfies
$$
 \lim_{x\to\infty}x^{2p}\Pr(K>x\mid\det G>0)
 =\frac{\Gamma(2+p)}{2p^2}.
$$
Thus $\mathbb E[K^m\mid\det G>0]$ is finite exactly for $0<m<2p$
among positive orders. In particular, the conditional mean is infinite
at depths three and four and finite at every depth at least five.
The second moment is infinite at every finite depth greater than two.
On the negative-determinant component all positive moments are finite.
The sign of the two limiting off-diagonal entries is independent of $K$
conditional on either determinant sign.

This affects averages of actual trained networks. At depths three and four,
$\mathbb E[S_\varepsilon\mid\det G>0]/\varepsilon\to\infty$ even though
$S_\varepsilon=O_G(\varepsilon)$ on almost every fixed ray. At every depth
$N>2$ the analogous divergence of
$\mathbb E[(S_\varepsilon/\varepsilon)^m\mid\det G>0]$ holds for
$m\ge 2p$. These conclusions leave open the precise growth in
$1/\varepsilon$, and moment convergence where the limiting moment is finite.

## The Gaussian shape variable

The [raywise endpoint theorem](deep-small-initialization.md) gives
$K=(b^{-p}-\delta a^{-p})^{-1/p}$, where $a>b>0$ are the singular values
of $G$ and $\delta=\operatorname{sgn}(\det G)$. This theorem encodes the
training dynamics. The remainder of the proof evaluates its distribution.

Write
$$
 G=\begin{pmatrix}x+y&z-t\\z+t&x-y\end{pmatrix},\qquad
 X=x^2+t^2,\quad Y=y^2+z^2 .
$$
The four variables are independent normals of variance $1/2$, so $X,Y$ are
independent rate-one exponentials. The squared Frobenius norm is
$R^2=2(X+Y)$ and $\det G=X-Y$. Changing variables to $X+Y$ and
$X/(X+Y)$ gives independent gamma(shape two, rate one) and uniform
variables. Thus $R$ has the chi law with four degrees of freedom.
The determinant sign is independent of $R$ and
$T=|X-Y|/(X+Y)$, and $T$ is uniform on $(0,1)$ independently of $R$.
Define
$$
 D=\sqrt{1-T^2}=\frac{a^2-b^2}{a^2+b^2},\qquad
 h_\delta(d)=\frac{1}{\sqrt2}
 \big[(1-d)^{-p/2}-\delta(1+d)^{-p/2}\big]^{-1/p}.
$$
The identity for $D$ follows from $T=2ab/(a^2+b^2)$. Substitution gives
$K=R h_\delta(D)$. This is also an exact sampling law for either component.
For example, its conditional survival probability for $x>0$ is
$$
 \int_0^1(1+w)e^{-w}\,du,\qquad
 w=\frac{x^2}{2h_\delta(\sqrt{1-u^2})^2}.
$$
Here $(1+w)e^{-w}$ is the survival probability of $R^2/2$ at $w$.
Conjugation by $\operatorname{diag}(1,-1)$ preserves the Gaussian law,
the singular values and the determinant, and flips $G_{12}+G_{21}$.
The sign selection in the endpoint theorem then proves the independence claim.

## Tail and moment calculation

For positive determinant the difference in square brackets in $h_+(d)$
is $pd+O(d^3)$ at $d=0$. It is strictly increasing in $d$, and
$\Pr(D<d)=1-\sqrt{1-d^2}\sim d^2/2$. Inverting the strictly decreasing
$h_+$ near zero gives
$$
 \Pr(h_+(D)>x)\sim 2^{-p-1}p^{-2}x^{-2p}.
$$
In particular there is a finite constant $C$ such that this probability
is at most $C x^{-2p}$ for all $x>0$. Conditioning on $R$ and using this
bound, dominated convergence multiplies the tail coefficient by
$\mathbb E[R^{2p}]=2^p\Gamma(2+p)$. Integrating the resulting tail
against $m x^{m-1}$ proves the positive-moment threshold, including
logarithmic divergence of the defining moment integral at equality.

For negative determinant, $K=(b^{-p}+a^{-p})^{-1/p}\le b\le R$,
so all moments are finite. In fact its upper tail has the logarithmic rate
$$
 \lim_{x\to\infty}x^{-2}\log\Pr(K>x\mid\det G<0)=-2^{2/p}.
$$
By convexity, $(1-d)^{-p/2}+(1+d)^{-p/2}\ge2$ on $[0,1)$, with
equality at zero. Thus $h_-$ has maximum $H=2^{-1/2-1/p}$. The chi
tail of $HR$ yields the upper bound. For every $0<c<H$, the event
$h_-(D)>c$ has positive probability and is independent of $R$.
The tail of $cR$ on this event gives the lower bound as $c\uparrow H$.

The [fixed-scale bound](training-basins.md#boundedness-and-possible-endpoints)
gives $S_\varepsilon\le C_N(1+\varepsilon\|G\|_F)$ and hence finite
moments at each positive scale. At any sequence of scales tending to zero,
Fatou's lemma applied on the positive-determinant component shows that
the lower limit of the normalized $m$th moments is at least the limiting
moment. When the latter is infinite, this proves divergence of those
normalized moments along every such sequence.

## Prior work

Treviño's MAIS proposal and §12.3 of his paper ask about rates of
concentration; his Theorem 11.7 treats an invariant family of starts.
The distribution of singular values and condition numbers of a Gaussian
matrix is classical. The heavy-tail and moment statements concern the
specific singular-value function selected by this training problem.
The search on 27 November 2026 also covered Gaussian spectral gaps,
the diagonal-completion literature, and the comments and pull requests
in the upstream repository. Historical priority and external peer review
remain unverified.
[MAIS Problem 1(b)](https://github.com/Math-for-AI-Safety/MAIS/issues/32) ·
[Treviño, §§11–12](https://arxiv.org/html/2610.05551v1#S12.SS3) ·
[Gaussian condition numbers](https://doi.org/10.1137/070698932)

## Independent review and numerical checks

An independent internal reviewer challenged the passage from a raywise
limit to a statement about the expected smaller singular value. The proof uses
conditional Fatou along every sequence of scales in the divergent cases.
It claims no equivalence to a finite mean and no power law in the scale
for that expectation. The reviewer separately recovered the tail constant,
both moment boundaries and the negative-component logarithmic rate.
A Python check compares direct SVD coefficients from 150,000 Gaussian
matrices at depths three, four and five with quadrature of the exact law.
The largest absolute survival-probability discrepancy at the chosen
thresholds was 0.00472. At threshold $10^8$, numerical integration of the
positive tail reproduced the three limiting constants to relative error
below 0.000032. This check evaluates the distribution of the raywise
coefficient. A separate dense-layer integration tests the training theorem.
[Gaussian law replay](../examples/gaussian_error_tails.py) · [Layer integration](../examples/deep_small_initialization.py)
