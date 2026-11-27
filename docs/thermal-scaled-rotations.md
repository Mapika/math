# Escape time for diagonal completion on the plane of scaled rotations

Mark Marosi and GPT · A human–AI collaboration

Consider balanced deep linear networks at width two, integer depth $N\ge2$,
and inverse temperature $\beta>0$. The loss is
$E(W)=\tfrac12\sum_{i=1}^2(W_{ii}-1)^2$. Put
$$
 J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
 k=(N-1)/2,\quad \nu=2/N.
$$
We study the free-energy flow of $E-\beta^{-1}S_N$ with the balanced
product metric. All times below use the sum of the $N$ terms of its
mobility operator as in equation (5) of Treviño. [Flow and entropy formulas](https://arxiv.org/html/2610.05551v1#S2)

**Scope.** The starts $W_0=x_0I+y_0J$ with $y_0\ne0$ form a two-dimensional
subset of the four-dimensional matrix space. Along its initialization rays
the zero-temperature endpoints approach $I$ as the initialization shrinks.
This family therefore samples a zero-probability event under Gaussian
initialization and selects a different limiting endpoint from the one typical of
deeper networks. [Generic escape near rank one](thermal-small-initialization.md)

**First-passage time.** Put $v_0=|y_0|$ and fix $Y>v_0$. At zero temperature
the trajectory converges to $I+y_0J$. At every finite inverse temperature
the first time $T_\beta(Y)$ at which $|y(t)|=Y$ is finite. For fixed initial
data and $Y$, as $\beta\to\infty$,
$$
 T_\beta(Y)=\frac{\beta}{k}\int_{v_0}^{Y}
             \frac{(1+v^2)^{1/N}}{v}\,dv+O(1).
 \tag{1}
$$
The level can for example be set to $Y=v_0+\delta$ to measure a prescribed
displacement $\delta$ of an unobserved entry from its zero-temperature
endpoint. In the intervening window $t_\beta\to\infty$,
$t_\beta/\beta\to0$, the full matrix $W_\beta(t_\beta)$ tends to
$I+y_0J$. For $W_0=\varepsilon(aI+bJ)$ with $b\ne0$ and fixed $Y>0$, the
sequential limit is
$$
 \lim_{\varepsilon\downarrow0}\frac{1}{\log(1/\varepsilon)}
       \lim_{\beta\to\infty}\frac{T_\beta(Y)}{\beta}
       =\frac{2}{N-1}.
 \tag{2}
$$
The error in (1) may depend on the starting point. Equation (2) specifies
the order of limits.

**Late-time profile.** At fixed $\beta$, $W(t)=x(t)I+y(t)J$ exists at all
positive times and, with $v=|y|$,
$$
 v(t)\sim\left(\frac{N-1}{N\beta}t\right)^{N/2},\qquad
 v(t)^2(x(t)-1)\longrightarrow\frac{N-1}{2N\beta}.
 \tag{3}
$$
In particular $E(W(t))\sim ((N-1)/(2N\beta))^2v(t)^{-4}$ and
$W(t)/\|W(t)\|_F\to\operatorname{sgn}(y_0)J/\sqrt2$.

### Reduction at equal singular values

At $W=xI+yJ$ write $r=\sqrt{x^2+y^2}>0$. Both $WW^T$ and $W^TW$ equal
$r^2I$, so the balanced mobility multiplies every matrix by $Nr^{2-\nu}$.
The width-two Menon–Yu entropy, up to an additive constant, is
$$
 S_N(s_1,s_2)=\tfrac12\log
       \frac{s_1^2-s_2^2}{s_1^{2/N}-s_2^{2/N}}.
$$
It extends smoothly across $s_1=s_2=r$, where its value is
$\tfrac12\log N+(1-1/N)\log r$. By symmetry each singular derivative
there is $(1-1/N)/(2r)$. The Euclidean matrix gradient therefore equals
$(1-1/N)W/(2r^2)$. The loss gradient is $(x-1)I$. This gives
$$
 \dot x=Nr^{2-\nu}(1-x)+(k/\beta)r^{-\nu}x,\qquad
 \dot y=(k/\beta)r^{-\nu}y.
 \tag{4}
$$
The smooth full matrix field is tangent to the displayed plane, hence local
uniqueness makes it invariant. At $\beta=\infty$, $y$ stays at $y_0$ and
$x-1$ solves a linear decay equation with coefficient $Nr^{2-\nu}\ge
Nv_0^{2-\nu}$. This also keeps $x$ between $x_0$ and $1$ and gives global
existence at zero temperature. [Menon and Yu](https://arxiv.org/abs/2509.09088) · [Treviño, equations (3)–(7)](https://arxiv.org/html/2610.05551v1#S2)

### Passage along the plane

For finite $\beta$, introduce $u=\log(v/v_0)$ and $L=\beta N/k$. By (4),
$$
 v=v_0e^u,\qquad
 \frac{dx}{du}=-L(x^2+v^2)(x-1)+x,\qquad
 \frac{dt}{du}=\frac{\beta}{k}(x^2+v^2)^{1/N}.
 \tag{5}
$$
The strip $|x|\le M$ is forward invariant for any
$M>\max(|x_0|,2,\sqrt{2/L})$. At $M$ the vector field points left since
$M-1>M/2$ and $LM^2>2$. At $-M$ it points right by the same bounds.
The solution thus extends to every finite $u$. The time integral in (5)
diverges as $u\to\infty$, since its integrand is at least
$(\beta/k)v_0^\nu e^{\nu u}$. This proves global existence in physical time
and strict passage through every larger level.

For $\beta\ge1$, choose a common $M$ by using $L=N/k$ in the strip bound.
Variation of constants in $d(x-1)/du=-Lr^2(x-1)+x$ gives
$$
 |x(u)-1|\le |x_0-1|e^{-Lv_0^2u}+\frac{M}{Lv_0^2}.
 \tag{6}
$$
On $0\le u\le U=\log(Y/v_0)$, the function
$x\mapsto(x^2+v^2)^{1/N}$ has a uniformly bounded derivative for
$|x|\le M$ and $v_0\le v\le Y$. Integrating (6) over this interval bounds
the error of replacing $x$ with $1$ in $kT_\beta(Y)/\beta$ by $O(1/\beta)$.
Changing variables from $u$ to $v$ proves (1). With $v_0=\varepsilon|b|$,
the difference between the integral in (1) and $\log(Y/v_0)$ tends to the
finite integral of $((1+v^2)^{1/N}-1)/v$ from $0$ to $Y$. This proves (2).

For the stated intervening window, fix $Y=2v_0$. Equation (1) places
$t_\beta$ before this level for large $\beta$. Up to this level the strip
bound and $r\ge v_0$ give $c\beta u\le t(u)\le C\beta u$ in (5), with
$0<c<C$ independent of $\beta\ge1$. At time $t_\beta$, this implies
$u\to0$ and $\beta u\to\infty$. Therefore $v\to v_0$ and (6) gives $x\to1$.

### Escape as time tends to infinity

The strip gives $x/v\to0$. Hence (4) implies
$d(v^\nu)/dt=(\nu k/\beta)(v/r)^\nu\to\nu k/\beta$, proving the first
asymptotic in (3). For the second, put $w=v^2(x-1)$. Equation (5) gives
$$
 \frac{dw}{du}=v^2-\bigl[L(x^2+v^2)-3\bigr]w .
$$
The coefficient $A=L(x^2+v^2)-3$ tends to infinity and $v^2/A\to1/L$.
For any $\eta>0$ and sufficiently large $u_1$, this forcing ratio stays
in $[1/L-\eta,1/L+\eta]$ and $A>1$. Variation of constants writes $w(u)$
as the sum of $w(u_1)e^{-\int_{u_1}^u A}$ and a weighted integral of
the forcing ratio with total weight $1-e^{-\int_{u_1}^u A}$. Letting
$u\to\infty$ and then $\eta\downarrow0$ gives the stated limit. The loss
and direction follow from $E=(x-1)^2$ and $\|W\|_F=\sqrt2\,r$.

### Literature check, 27 November 2026

MAIS issue 32, posted 31 August 2026, asks for the time spent near an
unregularized completion. Treviño's preprint of 4 October establishes generic
unboundedness for $N>2$ and explicitly poses metastability and quantitative
escape as further questions. Chen, Kotwal and Menon's 5 December 2025 preprint
treats energies that depend symmetrically on the singular values. Our energy
depends on $x$, which varies even at fixed $r$ on this plane. Searches for
matrix completion with finite-temperature escape, shadowing, skew or rotation
invariant initial conditions, and for upstream issues and pull requests in
all states located no matching formula. This check establishes the scope
of the comparison; public priority remains unverified.
[MAIS Problem 1(c)](https://github.com/Math-for-AI-Safety/MAIS/issues/32) ·
[Treviño, §§12.2 and 12.4](https://arxiv.org/html/2610.05551v1#S12.SS2) ·
[Chen, Kotwal and Menon](https://arxiv.org/abs/2512.06137)

### Computational check

The [numerical replay](../examples/thermal_scaled_rotations.py) integrates the full
four-coordinate matrix field using a dense singular value decomposition.
It compares the first-passage coefficient in (1) at depths 2, 3 and 5
and inverse temperatures 30, 100 and 300. A second integration in the
reduced coordinates checks the residual and growth in (3) on
$100\le v\le 200$. Both checks use floating-point arithmetic.

### Independent adversarial review, 27 November 2026

An independent internal reviewer derived the planar flow from the original
mobility and entropy formulas. The entropy extends smoothly across coincident
positive singular values. Its derivative in either singular-value coordinate
at $(r,r)$ is $(1-1/N)/(2r)$. The sum of the $N$ mobility terms then gives
the coefficient $k=(N-1)/2$ in (4). The reviewer checked invariance of the
plane, both sides of the invariant strip, the change of time variable and
both constants in (3). [Treviño, equations (3)–(6)](https://arxiv.org/html/2610.05551v1#S2) · [Menon and Yu, Theorem 4 and Remark 5](https://arxiv.org/html/2509.09088v1#S3)

The strongest objection concerns the order of limits. The relaxation bound
in (6) deteriorates as $v_0=\varepsilon|b|$ approaches zero. Equation (2)
first takes $\beta\to\infty$ at fixed $\varepsilon>0$, so (1) gives the
integral for that starting point. The subsequent $\varepsilon\downarrow0$
limit follows from the logarithmic behavior of this integral at its lower
endpoint. A joint limit would require a separate estimate uniform in the
initialization scale. The proof covers an invariant plane of Gaussian
measure zero. The [generic sequential result](thermal-small-initialization.md)
uses a different argument near rank one.
[MAIS Problem 1(c)](https://github.com/Math-for-AI-Safety/MAIS/issues/32)

The reviewer reran the numerical replay at depths 2, 3 and 5. The largest
relative error in its late-time checks was $2.5\times10^{-5}$.
An additional check used central differences of the free energy and summed
the mobility terms directly. Across nine depth–matrix combinations,
including repeated singular values and both determinant signs, its largest
entrywise discrepancy from the replay's matrix velocity was below
$2\times10^{-10}$. [Numerical replay](../examples/thermal_scaled_rotations.py)
