# An exact depth-two escape clock for width-two diagonal completion

Mark Marosi and GPT · A human–AI collaboration

For the loss $\tfrac12((W_{11}-1)^2+(W_{22}-1)^2)$, use the balanced
depth-two product metric and fiber entropy $S_2$. Fix an invertible ray
$G$ and start at $\varepsilon G$. Let $P_\varepsilon$ be the limiting
product of ordinary, zero-temperature training. Take either of these
two cases:

* $\det G>0$ and $G_{21}-G_{12}\ne0$.
* $\det G<0$ and $G_{12}+G_{21}\ne0$.

Together they cover almost every real two-by-two product, including
Gaussian product entries at every fixed positive initialization scale.
For every fixed $\rho>0$, begin the exit clock at a fixed time (depending
on $\varepsilon,\rho,G$) after which the ordinary trajectory stays within
$\rho/4$ of $P_\varepsilon$. Let $T_{\beta,\varepsilon}$ be the first
physical time thereafter at Frobenius distance $\rho$ from $P_\varepsilon$
under the flow of $E-\beta^{-1}S_2$. Then
$$
 \lim_{\varepsilon\downarrow0}
  \frac{1}{\log(1/\varepsilon)}
  \lim_{\beta\to\infty}\frac{T_{\beta,\varepsilon}}{\beta}=2.       \tag{1}
$$
In fact the inner limit has a closed formula, and subtracting
$2\log(1/\varepsilon)$ leaves a finite, ray- and radius-dependent limit.
Time uses the sum of the two mobility terms. The order of limits in (1)
is part of the statement.

## Exact field on the fitted surface

Write an invertible fitted product in the form
$$
 W(p,w)=\begin{pmatrix}1&p-w\\p+w&1\end{pmatrix},\quad
 r=\sqrt{1+w^2},\qquad \det W=r^2-p^2 .
$$
Let $l$ be the sum of the singular values. Then
$l^2=\|W\|_F^2+2|\det W|$ gives $l=2r$ on the positive component
and $l=2|p|$ on the negative component. Menon–Yu entropy restricts
to $\tfrac12\log l$ up to an additive constant. The depth-two mobility
acts by $A(H)=LH+HR$ with $L=(WW^T)^{1/2}$ and $R=(W^TW)^{1/2}$.
Here $L=(WW^T+|\det W|I)/l$ by the two-dimensional Cayley–Hamilton
identity, and similarly for $R$. [Menon and Yu](https://arxiv.org/abs/2509.09088) ·
[Product and entropy conventions](https://arxiv.org/html/2610.05551v1#S2)

For the metric induced on the fitted surface, the effective mobility in
the two missing entries is the Schur complement of the diagonal-coordinate
block of $A$. Both square roots have off-diagonal entry $b=2p/l$.
If $L_{11}=u,L_{22}=v$, then $R_{11}=v,R_{22}=u$ and $u+v=l$.
In the diagonal block $A_{DD}=lI$, each entry in the mixed block equals
$b$, and the off-diagonal-coordinate block is $\operatorname{diag}(2u,2v)$
in entry order $12,21$. Transforming the Schur complement to $(p,w)$ gives
$$
 M=\begin{pmatrix}l/2-2b^2/l&2pw/l\\2pw/l&l/2\end{pmatrix}.
$$
The slow velocity is $M\nabla_{p,w}(\tfrac12\log l)$.
[Regular slow-flow derivation](thermal-regular-flow.md)

* On $\det W>0$, $w'=w/(2r)$ and $p'=pw^2/(2r^3)$. Thus $p/r$ is
  conserved. At a nonstationary point put $v=|w|$.
* On $\det W<0$, put $m=|p|>r$. Then $w'=w/(2m)$ and
  $m'=(m^2-1)/(2m^2)$. Hence $w/\sqrt{m^2-1}$ is conserved. Put
  $v=\sqrt{m^2-1}>0$. This includes $w=0$.

On both components the slow-time clock and its primitive are
$$
 \frac{dv}{d\tau}=\frac{v}{2\sqrt{1+v^2}},\qquad
 H(v)=2\left(\sqrt{1+v^2}+\log\frac{v}{1+\sqrt{1+v^2}}\right).
                                                               \tag{2}
$$
Thus $H(v(\tau))-H(v(0))=\tau$. In the positive component each
moving curve is given by $(p,w)=(C\sqrt{1+v^2},\eta v)$, where $|C|<1$
and $\eta=\pm1$. In the negative component it is given by
$(p,w)=(e\sqrt{1+v^2},Kv)$, where $e=\pm1$ and $|K|<1$.

## Where ordinary training enters the curve

The [depth-two factor solution](depth-two-gaussian.md#the-deterministic-endpoint)
uses balanced factors $A,B$ for $G$, scaled by $\sqrt\varepsilon$
at initialization. If $s_i,d_i$ are the sum and difference of row $i$
of $A,B^T$ at unit scale, then their terminal rows are
$$
  \tfrac{\sqrt\varepsilon}{2}(\lambda_i s_i+\lambda_i^{-1}d_i),
  \qquad
  \tfrac{\sqrt\varepsilon}{2}(\lambda_i s_i-\lambda_i^{-1}d_i).
$$
When $s_i\ne0$ the positive multipliers satisfy
$\varepsilon\lambda_i^2\|s_i\|^2
=2+\sqrt{4+\varepsilon^2\|s_i\|^2\|d_i\|^2}$. The final diagonal
entries are one. This row flow is the decoupling of Shin and Yun.
[Shin and Yun, Proposition 4.1 and Appendix E.1](https://arxiv.org/html/2603.04703v1#S4.SS1)

**Positive determinant.** Use the balanced factors
$A=R_\phi D^{1/2}$ and $B=D^{1/2}R_\phi$ from the
[positive polar decomposition](depth-two-gaussian.md#positive-determinant),
where $D$ is positive definite and $R_\phi$ is a rotation. Specifically
$2\phi=\arg(G_{11}+G_{22}+i(G_{21}-G_{12}))$. Under the stated
nonzero-skew hypothesis, both $\sin\phi$ and $\cos\phi$ are nonzero.
Then $s_i$ are independent rows and
$d_1=-\tan\phi\,s_2$, $d_2=\tan\phi\,s_1$. Thus
$\lambda_1\|s_1\|=\lambda_2\|s_2\|$. With $n_i=s_i/\|s_i\|$ and
$C=n_1\cdot n_2\in(-1,1)$, the terminal rows of the first factor are
$L n_1-B_0 n_2,\ L n_2+B_0 n_1$, and those of the transposed second
factor are $L n_1+B_0 n_2,\ L n_2-B_0 n_1$. Here
$L=\sqrt\varepsilon\lambda_1\|s_1\|/2$ and
$LB_0=\varepsilon\tan\phi\,\|s_1\|\|s_2\|/4$.
Their diagonal products give $L^2-B_0^2=1$. Their off-diagonal
products give $w_0=2LB_0$ and $p_0=C(L^2+B_0^2)=C\sqrt{1+w_0^2}$.
Consequently the curve parameters $C,\eta$ are independent of scale,
and its initial amplitude in (2) is exactly
$$
 v_0=A_G\varepsilon,\qquad A_G=|\tan\phi|\|s_1\|\|s_2\|/2>0.
$$

**Negative determinant.** Write $G=QP$ in polar form. For the reflection
$Q$, take a fixed unit axis $u$ and $v_\perp=(-u_2,u_1)$. Set
$U=u^TP^{1/2}, V=v_\perp^TP^{1/2}$ and $c=2|u_1u_2|$. The off-diagonal
sum hypothesis gives $c>0$. The
[negative-determinant endpoint formula](depth-two-gaussian.md#exact-negative-determinant-size-at-positive-scale)
gives $s_i=2u_i U$, $d_i=-2(v_\perp)_i V$,
$\lambda_1/\lambda_2=|u_2/u_1|$, and
$-\det P_\varepsilon=\varepsilon^2 c^2|\det G|$. Taking the skew
part of the two terminal row products above gives
$$
 w_0=\tfrac{\varepsilon}{4}
 \left((\lambda_1/\lambda_2)s_1\cdot d_2
       -(\lambda_2/\lambda_1)s_2\cdot d_1\right)
 =-\varepsilon c\, U\cdot V .
$$
Because $p_0^2-1=w_0^2-\det P_\varepsilon$, the clock amplitude is
$v_0=A_G\varepsilon$ with $A_G=c\sqrt{(U\cdot V)^2+|\det G|}>0$.
In particular $K=w_0/v_0$ is fixed along the entire initialization
ray and $|K|<1$. The sign $e$ of $p_0$ is also fixed, by continuity
of the factor solution and $|p_0|>1$.

For direct evaluation put $x=(G_{11}+G_{22})/2$, $y=(G_{11}-G_{22})/2$,
$z=(G_{12}+G_{21})/2$ and $b=(G_{21}-G_{12})/2$. In the positive
case the explicit decomposition gives
$$
 A_G=|b|\sqrt{z^2+\det G}/\sqrt{x^2+b^2},\quad
 C=z/\sqrt{z^2+\det G},\quad \eta=\operatorname{sgn}b .
$$
Indeed the diagonal entries of $D$ are $\sqrt{x^2+b^2}\pm y$, and its
off-diagonal entry is $z$. On the negative component the polar
reflection gives $c=|z|/\sqrt{y^2+z^2}$. In the oriented orthonormal
basis $(u,v_\perp)$ the skew coefficient of $G=QP$ is $-U\cdot V$;
it is invariant under change of oriented orthonormal basis. The sign
of the limiting symmetric branch is $\operatorname{sgn}z$ by the
negative-determinant row solution. This gives
$$
 A_G=c\sqrt{b^2+|\det G|},\quad
 K=b/\sqrt{b^2+|\det G|},\quad e=\operatorname{sgn}z .
$$

## First exit and the outer limit

Let $X(v)=(p(v),w(v))$ denote the curve for the ray. Frobenius
distance on the fitted surface is $\sqrt2$ times Euclidean distance
in these coordinates. Define $v_\rho(v_0)>v_0$ by
$$
 \sqrt2\,|X(v_\rho(v_0))-X(v_0)|=\rho.
$$
Each coordinate of $X$ is monotone. On the positive branch the $w$
coordinate has derivative of magnitude one. On the negative branch the
$p$ coordinate has derivative of magnitude $v/\sqrt{1+v^2}>0$.
Thus distance from $X(v_0)$ increases strictly with positive derivative
for $v>v_0$, and it grows without bound. This gives a unique transverse
first crossing. Each finite piece of the curve is regular, since the
determinant is $(1-C^2)(1+v^2)$ or $-(1-K^2)v^2$ on its respective
component. At each fixed $\varepsilon$ the compact tracking estimate in
the [regular-flow theorem](thermal-regular-flow.md) applies through the
crossing. Continuity on fixed initial intervals excludes an earlier
post-entry exit just as in its proof. The physical crossing is therefore
$$
 T_{\beta,\varepsilon}=
 \beta\{H(v_\rho(v_0))-H(v_0)\}+O_{G,\rho,\varepsilon}(1).
$$
As $v_0\downarrow0$, continuity and strict increase of distance from
$X(0)$ give $v_\rho(v_0)\to v_\rho(0)>0$ (bracket this positive root
on either side). Since $H(v)=2+2\log(v/2)+O(v^2)$,
$$
 \lim_{\varepsilon\downarrow0}
 \left(\lim_{\beta\to\infty}T_{\beta,\varepsilon}/\beta
       -2\log(1/\varepsilon)\right)
 =H(v_\rho(0))-2-2\log(A_G/2).
$$
This proves (1), including symmetric negative-determinant rays that
satisfy the off-diagonal sum condition. Positive-determinant symmetric
positive definite fits are stationary under the projected flow.
Negative-determinant rays with vanishing off-diagonal sum approach a
one-entry diagonal rest point under ordinary training. The stated
hypotheses exclude both behaviors.

## Scope and checks

On 27 November 2026 we checked the original MAIS proposal, the public
submissions, and the literature on depth-two entropic diagonal completion
and metastability. Treviño poses the escape-time problem, and his generic
unboundedness theorem assumes depth above two. Chen, Kotwal and Menon
treat spectral energies. The metric, entropy, ordinary row solution,
and the general singular perturbation reduction are prior inputs. The
exact fitted flow, ray amplitudes and sequential clock above use the
specific width-two diagonal loss. Public priority and external peer
review remain unverified. [MAIS Problem 1(c)](https://github.com/Math-for-AI-Safety/MAIS/issues/32) ·
[Treviño, §§12.2, 12.5](https://arxiv.org/html/2610.05551v1#S12.SS2) ·
[Chen, Kotwal and Menon](https://arxiv.org/abs/2512.06137)

The [numerical replay](../examples/thermal_depth_two.py) compares the curve
positions to the independent SVD factor solution and their velocities to
a restricted-metric computation. It integrates the full four-entry
thermal ODE for three rays, including a negative-trace start and a
symmetric negative-determinant start, at $\beta=200,600,1800$.
At $\varepsilon=0.4$ and $\rho=0.24$, the three predicted slow times are
1.089845, 1.417784 and 1.113772. The physical-time discrepancies at
$\beta=1800$ were respectively $-3.255,-1.545,-1.264$. The replay
also checks the centered expression at scales $10^{-8}$ and $10^{-40}$.
These are floating-point illustrations of the written argument.

An independent internal reviewer rederived both finite-scale skew amplitudes,
the projected metric and the transverse exits at every fixed radius. The
strongest objection concerned loss of uniform tracking near the singular
boundary on the negative-determinant component. Along the slow path its
determinant magnitude is at least $(1-K^2)v_0^2>0$ at each fixed
initialization scale. The proof uses compact tracking at that scale before
passing to the initialization limit. The reviewer also checked the
symmetric negative-determinant case and replayed the three-ray experiment.
