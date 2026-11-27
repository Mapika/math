# Singular escape in every width at least three

Mark Marosi and GPT · A human–AI collaboration

For width $d\ge3$, integer depth $N\ge2$ and inverse temperature $\beta>0$,
there are invertible trajectories of the full diagonal-completion flow on
which $d-1$ singular values tend to infinity and the remaining one tends
to zero. The observed loss tends to $1/2$. These examples answer the
existence question for singular escape at infinity in each such width.
They are invariant families of measure zero. [Treviño, §12.4](https://arxiv.org/html/2610.05551v1#S12.SS4)

Set $b=d-1$, $L=b-1$ and let $P=\mathbf1_b\mathbf1_b^T/b$. Begin at
$$
 W=\operatorname{diag}(aP-c(I_b-P),-h),\qquad a,c,h>0 .
$$
The observed diagonals are $x=(a-Lc)/b$ on the first block and $-h$ on
the singleton. Use $\alpha=2/N$, $q=2-\alpha$, $\nu=N-1$, and define
$$
 C=\frac{\alpha\nu\binom d2}{\beta(L^\alpha+L)},\qquad
 D=\frac{L^{-\alpha}+L}{\beta C}.
$$
The entire forward trajectory exists, stays in this family and satisfies
$$
 x\longrightarrow1,\qquad \frac{c^\alpha}{t}\longrightarrow C,\qquad
 \frac{a}{c}\longrightarrow L,\qquad
 \frac{W}{c}\longrightarrow \operatorname{diag}(bP-I_b,0).
 \tag{1}
$$
The singleton singular value satisfies
$$
 \begin{cases}
 h(t)\displaystyle\sim
  \left(\frac{(1-\alpha)N}{1+(1-\alpha)D}\,t\right)^{-1/(1-\alpha)},&N>2,\\[5pt]
 h(t)\sim C_0 t^D e^{-2t}\quad\text{for a constant }C_0>0,&N=2 .
 \end{cases}                                                     \tag{2}
$$
The [scaled-rotation block family](thermal-wide-blocks.md) gives independent
examples in odd widths and positive-loss escape with several trapped
singular values. Here a real permutation-invariant block of any size
$b\ge2$ supplies the $d-1$ expanding singular directions.

## Equations and completeness

For a pair of singular values $s,t>0$, put
$$
 \mu(z)=\frac{\sum_{j=0}^{N-1}jz^j}{\sum_{j=0}^{N-1}z^j},\qquad
 u(s,t)=\mu((s/t)^\alpha).
$$
The contribution to $Ns\,\partial_s S_N$ from the shared entropy term
is $u(s,t)$; in particular $u(s,t)+u(t,s)=\nu$, $0<u<\nu$,
and $u(s,s)=\nu/2$. Denote the full sum for one $a,c,h$ index by
$$
 A=L u(a,c)+u(a,h),\quad
 B=(L-1)\nu/2+u(c,a)+u(c,h),\quad
 H=u(h,a)+L u(h,c).
$$
These satisfy $A+LB+H=\nu\binom d2$ by summing over all pairs, and
$A+B\ge u(a,c)+u(c,a)=\nu$. The balanced mobility is diagonal on
matrices diagonal in the same singular frames, with multiplier $Ns^q$
on an $s$ entry. The ordinary residual is a scalar on each physical
block, so shares the symmetric eigenbasis with $W$. Including the
signs of the eigenvalues in the entropy gradient gives
$$
 \dot a=N a^q(1-x)+\beta^{-1}A a^{1-\alpha},\qquad
 \dot c=N c^q(x-1)+\beta^{-1}B c^{1-\alpha},\qquad
 \dot h=h^{1-\alpha}[-Nh(1+h)+H/\beta].
 \tag{3}
$$
Smoothness of the full matrix field at repeated positive singular
values justifies invariance and (3), even at crossings. [Menon and Yu](https://arxiv.org/abs/2509.09088) ·
[Treviño, metric and entropy](https://arxiv.org/html/2610.05551v1#S2)

Because $H\le b\nu$, $h$ is bounded above. The radial sum
$J=a^\alpha+L c^\alpha+h^\alpha$ has derivative
$$
 \dot J=2b x(1-x)-2h(1+h)+\alpha\nu\binom d2/\beta .           \tag{4}
$$
Its bounded upper derivative bounds all three singular values on every
finite time interval. There each $s=a,c,h$ satisfies $\dot s\ge-Ks^q$
for some finite $K$, by the bounded ordinary residuals and positivity
of the entropy drift. Since $q\ge1$ this excludes finite-time rank
loss and gives global existence.

## Simultaneous expansion and collapse

Suppose first $p=1-\alpha>0$. The ordinary loss cancels from
$$
 \frac{d}{dt}(a^{-p}+c^{-p})
 =-\frac p\beta(A/a+B/c)\le-\frac{p\nu}{\beta\max(a,c)}.
$$
At $N=2$ instead $(\log(ac))'=(A/a+B/c)/\beta$. On any globally
bounded orbit the first expression would become negative, or in the
second case the product would become unbounded. Hence $\max(a,c)$ is
unbounded at every depth.

The free energy decreases. Each entropy pair has the upper bound
$O_N(1)+(1-1/N)\log\max(1,a,c,h)$, so
$|x-1|=O(1+\sqrt{\log\max(1,a,c)})$. Along any subsequence with
$\max(a,c)\to\infty$ this implies $a/c\to L$, since $a-Lc=bx$.
For $N>2$ the positive decreasing sum $a^{-p}+c^{-p}$ thus tends
to zero on the full time axis. For $N=2$ the increasing product $ac$
tends to infinity on the full time axis; the same energy bound then
implies both $a,c\to\infty$. In either case $a/c\to L$.
Now $H\to0$, since $h$ stays bounded and both other singular values
diverge. Above any fixed positive threshold (3) drives $h$ downward
uniformly at sufficiently late times, so $h\to0$.

The observed coordinate $x-1$ satisfies $\dot z=-Fz+G$ with
$$
 F=(N/b)(a^q+L c^q),\qquad
 G=(a^{1-\alpha}A-Lc^{1-\alpha}B)/(b\beta).
$$
Here $F\to\infty$ and $G/F=O(1/c)\to0$. Variation of constants gives
$x\to1$. Equation (4) now gives $\dot J\to\alpha\nu\binom d2/\beta$.
Since $J/c^\alpha\to L^\alpha+L$, this proves (1). The observed loss
$\tfrac b2(x-1)^2+\tfrac12(1+h)^2$ consequently tends to $1/2$.

For the rate of collapse let $\psi(z)=\mu(z)/z=1+O(z)$ as $z\downarrow0$.
Then
$$
 (\log h)'=-N h^{1-\alpha}(1+h)+R(t),\qquad
 R(t)=\frac1\beta
  \left[\frac{\psi((h/a)^\alpha)}{a^\alpha}
        +L\frac{\psi((h/c)^\alpha)}{c^\alpha}\right],\quad tR(t)\to D.
$$
For $p=1-\alpha>0$, $g=h^{-p}$ satisfies $\dot g=pN(1+h)-pRg$.
In time $\log t$ the quantity $g/t$ has linear damping $1+ptR\to1+pD$
and forcing $pN(1+h)\to pN$. This proves the first line in (2).

If $N=2$, $R=\beta^{-1}[(a+h)^{-1}+L(c+h)^{-1}]$ and
$(\log h)'\to-2$, so $h$ decays exponentially. Now $F\asymp t$ and
$G=O(1)$. The equation for $t(x-1)$ has damping $F-1/t$ and forcing
$tG$. Their ratio stays bounded, hence $x-1=O(t^{-1})$. Integrating
(4) gives $J=(\nu\binom d2/\beta)t+O(\log t)$. The identities
$J=a+Lc+h$ and $a-Lc=bx$ imply $c=Ct+O(\log t)$ and
$a=LCt+O(\log t)$. Therefore $R-D/t=O(\log t/t^2)$ is integrable.
The derivative of $\log h+2t-D\log t$ is integrable too; its finite
limit proves the positive prefactor in (2).

## Prior art and scope

The 27 November 2026 search compared symmetric equal-diagonal and
permutation-invariant initializations, incomplete matrix observations,
fixed-temperature entropy flow, and singular limits at infinity.
Treviño's corank-one repulsion result at greater depths treats finite
limits; the expanding active block here makes the whole product
unbounded. Earlier analyses of symmetric initializations for ordinary
training and spectral confining energies use different dynamics.
The original MAIS proposal and the current upstream submissions gave no
earlier example of this fixed-temperature escape in every width $d\ge3$.
Historical priority and external review remain unverified.
[Treviño, §§9 and 12.4](https://arxiv.org/html/2610.05551v1#S12.SS4) ·
[Shin and Yun](https://arxiv.org/abs/2603.04703) ·
[Chen, Kotwal and Menon](https://arxiv.org/abs/2512.06137) ·
[MAIS 1(c)](https://github.com/Math-for-AI-Safety/MAIS/issues/32)

The [replay](../examples/thermal_singular_escape.py) compares the reduced
equations with an independent dense full-matrix entropy flow at $t=1$.
Five cases cover widths 3 through 6, including even widths, and depths
2 through 5. The largest early Frobenius discrepancy was below
$6\times10^{-9}$. The reduced flow at $t=10^6$ checks both rates and
the limiting loss, including the logarithmic correction to the
depth-two exponential.

Two independent internal reviewers checked the reduced equations, both
negative eigenspaces and the factor $L^\alpha+L$ in the growth rate.
Their strongest objection concerned the positive constant $C_0$ at
depth two. Convergence of $tR$ to $D$ permits a drift in the centered
logarithm of $h$. The bound $x-1=O(t^{-1})$ and the radial identity
give $a=LCt+O(\log t)$ and $c=Ct+O(\log t)$. Consequently
$R-D/t=O(\log t/t^2)$ has a convergent integral, which establishes
the finite, positive prefactor.
