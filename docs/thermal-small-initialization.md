# How far a small initialization delays escape from a trained completion

Mark Marosi and GPT · A human–AI collaboration

Consider a balanced width-two linear network of integer depth $N>2$, with
loss $((W_{11}-1)^2+(W_{22}-1)^2)/2$ and Menon–Yu entropy regularization
at inverse temperature $\beta$. Fix a real matrix $G$ with nonzero
determinant and with $G_{12}+G_{21}$ and $G_{12}-G_{21}$ both nonzero.
Start the product at $\varepsilon G$. Let $P_\varepsilon$ be the
zero-temperature training endpoint and $J_e$ the limiting completion with
both diagonals one and both missing entries $e=\operatorname{sgn}(G_{12}+G_{21})$.

**Theorem.** Fix a sufficiently small radius $\rho>0$. For each sufficiently
small $\varepsilon$, choose a finite entry time independent of $\beta$ after which the zero-temperature
orbit stays within $\rho/4$ of $P_\varepsilon$. Let
$T_{\beta,\varepsilon}(\rho)$ be the first time after that entry time at
which the finite-temperature orbit has Frobenius distance $\rho$ from
$P_\varepsilon$. Using the sum normalization of the balanced mobility,
$$
 \lim_{\varepsilon\downarrow0}\frac{1}{\log(1/\varepsilon)}
 \lim_{\beta\to\infty}\frac{T_{\beta,\varepsilon}(\rho)}{\beta}
 =\frac{2^{2/N}}{N-1}.
$$
The inner limit in fact equals the displayed coefficient times
$\log(1/\varepsilon)$ plus a bounded remainder as $\varepsilon\downarrow0$.
The constant can depend on $G,N,\rho$. Independent standard Gaussian
product entries satisfy the hypotheses almost surely in either determinant
component. The result takes the low-temperature limit first and gives no
uniform remainder for a joint choice of temperature and initialization scale.

## Skew remaining after ordinary training

Write $\alpha=2/N$, $k=2-\alpha$, $w=(W_{21}-W_{12})/2$, and use signed
singular values $s>|t|$, $t$ having the determinant sign. At $P_\varepsilon$,
the [small-initialization theorem](deep-small-initialization.md)
gives $P_\varepsilon\to J_e$ and $|t|\sim K(G)\varepsilon$ with
$0<K(G)<\infty$. We also need
$$
       c_G\varepsilon^\alpha\le |w(P_\varepsilon)|
              \le C_G\varepsilon^\alpha.                         \tag{1}
$$
In the coordinates of that theorem let $u=(s+t)/2$, $v=(s-t)/2$,
$w=u\sin\phi$, $c=\cos\phi$, and
$A=\sum_{j=0}^{N-1}s^{\alpha(N-1-j)}|t|^{\alpha j}$.
The proof there provides an initial rescaled-time section with
$s_0/\varepsilon\to L$ for a sufficiently large fixed $L$, followed by
an increasing-$s$ segment ending at a small fixed $s=\eta$. At the first
section $\sin\phi$ tends to a nonzero number: the trace flow at fixed
rescaled time stays invertible and outside the symmetric subspace.
On this segment $c\ge2/3$, $|t|\le C_G\varepsilon$, and the ratio $|t|/s$
is bounded away from one. The last assertion follows from the proof's
inverse-power gap: at $s_0$ choose $L$ large compared to its finite
trace-flow limit for $|t|/\varepsilon$, and use its uniform gap estimate
up to $\eta$.

Dividing the angular equation by the equation for the increasing $s$ gives
$$
 \frac{d\log|\sin\phi|}{d\log s}=
 -\frac{sA}{N u s^k}
  \frac{(1-uc)c}{(1-uc)c-v\cos^2\theta}
 =-\alpha+O_G\big((\varepsilon/s)^\alpha+s\big).
$$
Indeed $A/s^k=1+O_N((|t|/s)^\alpha)$,
$s/u=2+O(|t|/s)$, and the last fraction is $1+O(s)$ because its
denominator stays bounded below. The error has uniformly bounded integral
in $d\log s$ from $s_0$ to $\eta$. Thus $|\sin\phi|$ at this exit is
bounded above and below by positive constants times $\varepsilon^\alpha$.

For completeness, after the exit the exact time derivative of
$\log|\sin\phi|$ is $-(A/u)(1-uc)c$. Its absolute integral is bounded
uniformly in small $\varepsilon$. Otherwise select a divergent sequence
of integrals and use the subsequence construction in the small-initialization
proof. On its fixed finite transient, the products approach a nonzero
rank-one trajectory, $s$ is bounded on both sides away from zero and
infinity, and $|t|=O_G(\varepsilon)$. In its terminal trapping ball
around $J_e$ the same bounds persist and the diagonal residual is integrable
uniformly. In both regions $A/u$ is bounded and $|1-uc|$ is at most the
Frobenius norm of the diagonal residual. This contradicts divergence.
At the endpoint $u\to1$, proving (1).

## The projected flow close to rank one

Conjugate by $\operatorname{diag}(1,-1)$ if necessary to take $e=1$.
On the fitted surface near $J_+$ write
$m=(W_{12}+W_{21})/2>0$, $r=\sqrt{1+w^2}$, $t=r-m$, $s=2r-t$.
The fitted matrix has entries $1,m-w,m+w,1$ in row order. Set $h=|t|$.
The surface coordinates are $(w,t)$, with $t\ne0$. In the singular
coordinates of the [metric calculation](deep-small-initialization.md#signed-singular-coordinates),
$\theta=\pi/2$, $u=r$, and $\phi=\arctan w$. Pulling the metric back gives
$$
 g_{ww}=\frac{4w^2}{r^2Ns^k}+\frac{2}{Ar^2},\qquad
 g_{wt}=-\frac{2w}{rNs^k},\qquad
 g_{tt}=\frac1{Ns^k}+\frac1{Nh^k}.
$$
In slow time the velocity is $g^{-1}dS$ for the restricted entropy
$$
 S(s,h)=\tfrac12\log\frac{s^2-h^2}{s^\alpha-h^\alpha}.
$$
This is the constrained entropy flow from the
[regular tracking theorem](thermal-regular-flow.md). Put
$\nu=\min(\alpha,1-\alpha)>0$. Uniformly as $(w,t)\to(0,0)$ with
$wt\ne0$, it obeys
$$
 \frac{w'}w=k2^{-\alpha}+O(w^2+h^\nu),\qquad
 \frac{t'}t=2^{-\alpha}+O(w^2+h^\nu).                         \tag{2}
$$
Here and below primes refer to slow time. To verify the estimates,
$s=2+O(w^2+h)$ and $A=s^k(1+O(h^\alpha))$. Inverting the metric gives
$g^{ww}=2^{k-1}(1+O(w^2+h^\alpha))$, $g^{wt}=O(wh^k)$
and $g^{tt}=Nh^k(1+O(h^k))$. Direct differentiation gives
$S_s=(1-1/N)/s+O(h^\alpha)$ and
$S_h=(\alpha/(2s^\alpha))h^{\alpha-1}(1+O(h^\alpha))$.
The coordinate derivatives are $S_w=(2w/r)S_s$ and
$S_t=\operatorname{sgn}(t)S_h-S_s$. Substitution gives (2);
the bounded term $-S_s$ contributes a relative $O(h^{1-\alpha})$ to $t'/t$.

## Time to a fixed exit radius

Write $a=|w|$. For the slow trajectory starting at $P_\varepsilon$,
$a_0$ is comparable to $\varepsilon^\alpha$ and $h_0$ is comparable to
$\varepsilon$. In particular $h_0/a_0\to0$. On a fixed sufficiently small
neighborhood, both logarithmic derivatives in (2) are positive and
$a'/a>h'/h$, because $k>1$. Up to its departure, the trajectory preserves
the signs of $w,t$ and satisfies $h/a\le h_0/a_0$. Along it,
$$
 \left|\frac{dm}{da}\right|\le a+C h/a
$$
since $m=\sqrt{1+a^2}-t$ and $|dt/da|$ is bounded by a constant times
$h/a$. By shrinking the neighborhood and then the initialization scale,
this bound is less than $1/2$. The squared distance from $P_\varepsilon$
is $2[(a-a_0)^2+(m-m_0)^2]$. As a function of $a>a_0$ it is strictly
increasing: $|m-m_0|\le(a-a_0)/2$ and $|dm/da|<1/2$. For all small
fixed $\rho$, the crossing is therefore unique and transverse. It remains
in the coordinate neighborhood since $a$ need only grow by at most
$\rho/\sqrt2$ and $h/a$ is bounded. At that crossing $a$ is bounded
above and below by positive constants depending on $\rho$ as $\varepsilon$
shrinks. Positivity of the logarithmic growth gives finite slow crossing
time $\tau_\rho$ for each scale. Up to that time,
$\int(a^2+h^\nu)\,d\tau$ is uniformly bounded: each of $a,h$ grows
at a logarithmic rate bounded below by a fixed positive constant.
Consequently (2) integrates to
$$
 \tau_\rho=\frac{1}{k2^{-\alpha}}\log(1/a_0)+O_{G,N,\rho}(1)
 =\frac{2^{2/N}}{N-1}\log(1/\varepsilon)+O_{G,N,\rho}(1).
$$
At each fixed $\varepsilon$ the segment through the transverse crossing
is compact and full rank, since $h>0$ there. The regular tracking estimate
therefore implies $T_{\beta,\varepsilon}(\rho)/\beta\to\tau_\rho$.
Its proof applies to this fixed radius by the transversality and strict
first-crossing property established above. This finishes the sequential limit.

## Scope and prior work

Treviño's Theorem 11.7 gives the skew exponent on an equal-diagonal family
of positive-determinant starts. The general small-scale endpoint proof
gives its singular-value coefficient; (1) controls the remaining skew
for generic rays of either determinant sign. The temperature dependence
comes from the distinct growth rates in the projected entropy metric.
Exactly symmetric starts have $w=0$ and bypass the faster direction.
This result addresses the sequential, generic-ray scaling question in
MAIS Problem 1(c). The case where temperature and initialization tend
to zero at comparable rates remains open here. Long-time physical training
at fixed temperature is treated in a companion paper.
[Fixed-temperature escape at greater depths](thermal-fixed-deep.md)

The 27 November 2026 prior-art
search covered the original issue, its submissions, Treviño's metastability
question, entropy gradients near the rank boundary and constrained gradient
flow. External review and priority remain open.
[Treviño, §§11–12](https://arxiv.org/html/2610.05551v1#S12.SS2) ·
[Original MAIS question](https://github.com/Math-for-AI-Safety/MAIS/issues/32) ·
[Entropy formula](https://arxiv.org/abs/2509.09088)


## Independent verification

An internal reviewer tested whether the compact tracking constants could
diverge as the initialization approaches rank one. At fixed initialization
the slow path through the transverse crossing stays full rank. The proof
takes the temperature limit there before using the slow equation to pass
to small scales. The reviewer independently checked the induced metric,
both logarithmic growth rates, the skew estimate and the first-exit argument.
A separate replay integrates the fast and slow equations in logarithmic
coordinates. For both determinant signs and depths three, five and eight,
the slopes between the two smallest tested scales were 0.79370053,
0.32987698 and 0.16988673. These are slopes between scales, while the
individual time-to-log ratios at scale $10^{-100}$ still have finite-scale
errors. The replay also checks the zero-temperature trajectory against
direct four-entry matrix integration at scale 0.1 and the slow field
against a direct metric evaluation. Finite-temperature trajectories at
fixed starts are checked separately in the regular-flow replay.
[Small-scale replay](../examples/thermal_small_initialization.py) · [Fixed-start replay](../examples/thermal_regular_flow.py)
