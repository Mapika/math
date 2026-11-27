# The rank-one basin for diagonal completion at every depth

Mark Marosi and GPT · A human–AI collaboration

Consider the balanced depth-$N$ linear network with real $2\times2$ layers,
$N\ge2$, and loss
$E(W)=\tfrac12((W_{11}-1)^2+(W_{22}-1)^2)$ on their product.
MAIS Problem 1(a) asks which rank-one initial conditions converge to the
hyperbola of rank-one completions. Treviño's Proposition 11.1 proves local
normal attraction along this hyperbola and excludes convergence to it from
full rank at fixed initialization scale. His Proposition 11.5 treats
specified full-rank families on the symmetric equal-diagonal plane and
Theorem 11.7 treats an equal-diagonal perturbation.
On 27 November 2026 we checked those statements, the issue and its discussion,
Shin and Yun's depth-two formula, the pinned formal-conjectures sources,
and issues and pull requests in formal-conjectures and Open Math Agents.
Searches covered rank-one basins, coordinate balance laws and signed
diagonal completion. We found no prior
global basin formula for the initial stratum below at arbitrary depth.
[MAIS issue 32, Problem 1(a)](https://github.com/Math-for-AI-Safety/MAIS/issues/32) ·
[Treviño, §11](https://arxiv.org/html/2610.05551v1#S11) ·
[Shin and Yun, Appendix E.1](https://arxiv.org/html/2603.04703v1#A5.SS1)

## Which starts reach the hyperbola?

Write the nonzero rank-one initial product as $W_0=suv^T$ with $s>0$ and
$u,v$ unit vectors. It reaches the hyperbola at infinite time exactly when
both coordinates of $u+v$ are nonzero. In this case put
$$
 c=s^{2/N}(u_1^2-v_1^2),\qquad
 \eta=\operatorname{sign}((u_1+v_1)(u_2+v_2)).
$$
There is a unique $H>0$ solving $H^4=c^2+4H^{4-2N}$, and the endpoint is
$$
 W_\infty=
 \begin{pmatrix}
 1 & \eta H^{N-2}(H^2+c)/2\\
 \eta H^{N-2}(H^2-c)/2 & 1
 \end{pmatrix}.
$$
If either coordinate of $u+v$ vanishes, the endpoint is the diagonal matrix
whose $i$th entry is one exactly when $u_i+v_i\ne0$. The expressions are
invariant under the simultaneous sign change of the singular vectors.
The zero initial product is stationary under balanced initialization.

### Balanced factor equations

Use a fixed hidden unit direction $e$ at each interface. Write the last
layer as $xe^T$, the first as $ey^T$, and each of the $N-2$ middle layers
as $hee^T$. Initially $h=s^{1/N}$, $x=hu$ and $y=hv$. This form is
preserved by the Euclidean layer gradients. Every balanced rank-one
factorization has this form in orthogonal hidden coordinates: adjacent
Gram matrices coincide, so the nonzero singular directions match at each
interface and the nonzero singular values coincide. More explicitly,
a singular value decomposition of the first layer followed by balance
recovers the same diagonal singular matrix in each successive layer.
Rank one of the product then forces rank one of each layer.

At all finite times $h=\|x\|=\|y\|>0$ and $W=h^{N-2}xy^T$.
For $N=2$, use the common norm for $h$ throughout; there are no middle
layers. Let $r_i=1-h^{N-2}x_i y_i$. Differentiating gives
$$
 \dot x_i=h^{N-2}r_i y_i,\qquad \dot y_i=h^{N-2}r_i x_i.
$$
For $N>2$ each middle scalar has derivative
$h^{N-3}\sum_i r_i x_i y_i$, also the derivative of $\|x\|$.
All factors vanishing would be an equilibrium of the polynomial layer
equations, so uniqueness precludes their vanishing together at finite time.
The coordinate differences $c_i=x_i^2-y_i^2$ are constant, with
$c_1=c$ and $c_2=-c$. The sign and vanishing of $x_i+y_i$ are preserved,
since its derivative is $h^{N-2}r_i(x_i+y_i)$.

Every forward trajectory in this factorization stays bounded. The
loss is decreasing, so the two diagonal entries stay bounded. An index
with $x_i^2\ge h^2/2$ has $y_i^2\ge h^2/2-|c|$. If $h$ were arbitrarily
large then $|h^{N-2}x_i y_i|$ would be arbitrarily large. Boundedness and
the polynomial layer vector field give global forward existence.

### Agreement with the end-to-end flow at rank one

One question in the independent internal review concerned uniqueness at the
singular product. The square matrices in the reduced vector field have
fractional powers, so smoothness on the invertible matrices alone does not
answer this. Differentiating the balanced layer product gives
$$
 \dot W=\sum_{k=1}^N (WW^T)^{(N-k)/N}R(W)(W^TW)^{(k-1)/N},
 \qquad R(W)=\operatorname{diag}(1-W_{11},1-W_{22}).
$$
Indeed, differentiating one layer gives the output-side partial product
times its transpose on the left of $R$, and the input-side partial
product's Gram matrix on the right. For our rank-one factors these
Gram matrices are the stated powers, with a zero exponent giving the
identity even at singular $W$.

Every product solution starting at rank one stays there at finite time.
While $W$ is bounded its derivative satisfies
$\|\dot W\|_F\le N\|R(W)\|_F\|W\|_{\rm op}^{2-2/N}$, so the positive
norm cannot reach zero in finite time by the scalar differential inequality
($2-2/N\ge1$). Near any nonzero rank-one point the two singular values
are separated. On a nearby interval where the smaller singular value
$\sigma_2$ is positive, it is simple. Multiplying the displayed equation
by its left and right singular vectors gives
$|\dot\sigma_2|\le N\|R(W)\|_{\rm op}\sigma_2^{2-2/N}$.
On a bounded time neighborhood this is at most $C\sigma_2$.
Gronwall's inequality on each positive interval excludes a left endpoint
at which $\sigma_2=0$. This proves local rank preservation at every
nonzero rank-one point; reaching full rank would require leaving at some
such point. On this fixed-rank manifold the two spectral projectors are
$WW^T/\|W\|_F^2$ and $W^TW/\|W\|_F^2$. Thus every positive power in the
equation is smooth there, giving uniqueness on the manifold. The balanced
factor solution is consequently the reduced trajectory in the question.
The norm inequality also gives uniqueness of the stationary solution
starting at zero.

### Convergence and exceptional starts

If $c\ne0$, then $h^2\ge |c|$ and $x_i^2+y_i^2\ge |c|$ for both indices.
The first and last layer contributions to the loss derivative give
$$
 \dot E\le -h^{2N-4}\sum_i (x_i^2+y_i^2)r_i^2.
$$
The two lower bounds give exponential convergence of the residuals to zero.
At a limit point $x_i y_i=h^{2-N}>0$,
$x_i^2=(\sqrt{c_i^2+4h^{4-2N}}+c_i)/2$, and $y_i^2=x_i^2-c_i$.
Summing the $x_i^2$ gives exactly the equation for $H$.
Its left side is strictly increasing from zero to infinity, and the right
side is a positive nonincreasing function. The signs of the two coordinates
at each index agree with the initial sign of $x_i+y_i$. These facts determine
the displayed endpoint and give the same limit at every accumulation point.

If $c=0$, then at each active index $y_i=\delta_i x_i$ with
$\delta_i\in\{-1,1\}$ fixed. A pair that starts at zero stays zero.
Write $z_i=x_i^2$. At a negative index,
$\dot z_i=-2h^{N-2}z_i(1+h^{N-2}z_i)$.
At a positive index,
$\dot z_i=2h^{N-2}z_i(1-h^{N-2}z_i)$.
Choose $K\ge1$ above the global bound on $h$. Each positive $z_i$ stays
above $\min(z_i(0),K^{2-N})$ since its derivative is nonnegative below
that barrier. If there is a positive index, $h$ thus stays bounded away
from zero and every negative index decays to zero. The loss derivative
bound above also gives $\int_0^\infty r_i^2\,dt<\infty$ at each positive
index. Bounded factors and their bounded derivatives imply bounded
$\dot r_i$, hence $r_i\to0$ there. With one positive index this gives
the stated one-entry diagonal limit. With two, both products are fitted
and the same endpoint calculation yields $H^N=2$. If there are no positive
indices, all $z_i$ decrease to limits. A positive limiting common norm
would keep the contraction rate bounded away from zero at every active
index, a contradiction. The limit is then zero.

## Small rank-one starts

For $W_0=\varepsilon s u v^T$ with both sums nonzero, replace $c$ by
$c_\varepsilon=(\varepsilon s)^{2/N}(u_1^2-v_1^2)$.
The unique root satisfies $H\to2^{1/N}$, so the endpoint converges to
$\left(\begin{smallmatrix}1&\eta\\\eta&1\end{smallmatrix}\right)$.
The finite-scale asymmetry obeys the exact identity
$$
 (W_\infty)_{12}-(W_\infty)_{21}
 = \eta H^{N-2}c_\varepsilon.
$$
Dividing by $\varepsilon^{2/N}$ gives a limit
$\eta 2^{(N-2)/N}s^{2/N}(u_1^2-v_1^2)$. In particular the coefficient
may vanish, in which case the fitted endpoint is symmetric at every scale.
This result answers the rank-one initial-condition clause of Problem 1(a).
A two-by-two matrix with four independent Gaussian entries has rank two
almost surely. Its small-scale endpoint law is the separate question in
Problem 1(b).

## Verification

An independent internal reviewer checked the exceptional basins and the
finite-scale formula. The singular-product uniqueness objection is addressed
above by controlling the smaller singular value before it can become positive.
A numerical replay integrates the gradients of the full dense layers with
rotated hidden bases for the generic starts. At depths 2, 3 and 5, the
maximum entry error at time 60 over the 24 examples with nonzero endpoints
was $3.23\times10^{-9}$. In the three all-negative examples the remaining
product norms were $4.5\times10^{-53}$, $4.35\times10^{-6}$ and
$1.71\times10^{-4}$. Such cases can approach zero slowly at higher depth.
Run `python3 examples/rank_one_flow.py` with NumPy.
[Numerical verification](../examples/rank_one_flow.py)
