# Which missing entry diverges at fixed temperature?

Mark Marosi and GPT · A human–AI collaboration

Fit the two diagonal entries of a real $2\times2$ product to one with a
balanced depth-$N$ network, inverse temperature $\beta>0$, and free
energy $E-S_N/\beta$. Use the sum normalization of the mobility. Write
$s\ge h>0$ for the product's singular values, $\alpha=2/N$, $k=2-\alpha$,
and let $N>2$ be an integer. Suppose the full-rank orbit is unbounded
and $|W_{12}(0)|\ne|W_{21}(0)|$. These hypotheses hold for almost every
full-rank start by Treviño's generic unboundedness theorem.

**Result.** The missing entry with larger initial absolute value dominates
the product at late times and retains its original sign. If its position
is $(i,j)$ and its initial sign is $e$, then
$$
 \frac{W(t)}{\|W(t)\|_F}\to e E_{ij},\qquad
 s(t)\sim\left(\frac{2(N-1)t}{N\beta}\right)^{N/2},\qquad
 h(t)\sim C(W_0,N,\beta)\,t^{N/[2(N-1)]},\qquad 0<C<\infty.
$$
Both measured diagonal entries approach one from above with
$$
 s(t)^2(W_{ii}(t)-1)\to(N-1)/\beta\quad (i=1,2),\qquad
 E(W(t))\sim\frac{(N-1)^2}{\beta^2 s(t)^4}.
$$
The hypotheses exclude equal initial off-diagonal magnitudes. The
scaled-rotation examples have two equal singular values and a different
leading coefficient. For every unbounded orbit, including exceptions,
the loss still tends to zero and $s^\alpha+h^\alpha$ has the linear
growth stated below. These results concern the original physical flow
as $t\to\infty$ at one fixed temperature. [Treviño, §§10 and 12.4](https://arxiv.org/html/2610.05551v1#S12.SS4) ·
[Scaled rotations](thermal-scaled-rotations.md)

## Fitted diagonals and a radial identity

Let $D$ extract the diagonal vector, $D^*$ insert it, $d=DW-\mathbf1$,
$r=|d|$, $B=DA_WD^*$, and $Y=A_W\nabla S_N$. The equations are
$\dot W=-A_WD^*d+Y/\beta$, $\dot d=-Bd+DY/\beta$.
The [no-return argument](thermal-global-escape.md) gives $s\to\infty$.
Entropy's logarithmic upper bound and decreasing free energy give
$r=O(1+\sqrt{\log s})$. On the singular values let
$$
 z=(h/s)^\alpha,\qquad
 \mu_2=\frac{\sum_{j=0}^{N-1}jz^j}{\sum_{j=0}^{N-1}z^j},\qquad
 \mu_1=N-1-\mu_2.
$$
In ordinary singular frames the two entries of $Y$ are
$s^{1-\alpha}\mu_1,h^{1-\alpha}\mu_2$, by differentiating
$S_N=\frac12\log\sum_{j=0}^{N-1}s^{\alpha(N-1-j)}h^{\alpha j}$.
In particular $\|Y\|\le C_Ns^{1-\alpha}$, and
$\|A_W\|\le Ns^k$. The first and last summands in $A_W$ give
$B\succeq s^{-\alpha}(W_{12}^2+W_{21}^2)I$:
for example $(WW^T)^{1-1/N}\succeq s^{-\alpha}WW^T$, and for each
of the two indices the sum of squared norms of its row and column
contains both missing entries. The two squared diagonal entries are
$O(1+\log s)$, so $B\succeq c s^k I$ on the tail.

Thus $r'\le-c s^k r+C s^{1-\alpha}$ and
$|s'|\le C(s^k r+s^{1-\alpha})$ almost everywhere; the scalar
norm inequalities hold in the upper derivative sense at zeros.
For $v=sr$ this gives, since $r/s\to0$,
$$
 v'\le s^k[-c v+C+C r^2+C r/s]\le s^k[-c v/2+C']
$$
on a sufficiently late tail. Scalar comparison gives $v=O(1)$.
In particular $r=O(1/s)$ and the loss tends to zero on every escaping orbit.

Set $J=\operatorname{tr}(W^TW)^{1/N}=s^\alpha+h^\alpha$.
In any singular frame $A_W\nabla J=2W$, since $N\alpha=2$.
The entropy is log-homogeneous with
$\langle W,\nabla S_N\rangle=1-1/N$. Hence
$$
 J'=\frac{2(1-1/N)}{\beta}-2\sum_i W_{ii}(W_{ii}-1).
$$
This tends to $b=2(1-1/N)/\beta>0$. Thus $J\sim bt$ and
$s$ is bounded above and below by positive multiples of $t^{1/\alpha}$.
For $N>2$ the error in $J'$ is integrable and $J-bt$ has a finite limit.

## Only a rank-one or an equal-magnitude direction can occur

On each compact band $0<a\le z\le b_0<1$, the singular values are
distinct, and $W/s$ has diagonal $O(1/s)$ and an off-diagonal limit
along any convergent subsequence. Because the limiting singular values
are distinct and nonzero, its left and right singular vectors pair
opposite coordinate axes. In particular
$\operatorname{diag}(u_i v_i^T)=o(1)$ uniformly on the band as
$s\to\infty$, where $(u_i,v_i)$ is an ordinary unit singular pair.
The singular-value equations give
$$
 (s_i^\alpha)'=(\alpha/\beta)\mu_i
                 -2s_i\langle u_i v_i^T,D^*d\rangle.
$$
The last term is $o(1)$ on the band by $sr=O(1)$. Consequently
$s^\alpha z'=(\alpha/\beta)(\mu_2-z\mu_1)+o(1)$.
The difference $z\mu_1-\mu_2$ is positive for $0<z<1$ when $N>2$.
After multiplication by $\sum z^j$, it is
$\sum_{j=1}^{N-1}(N-2j)z^j$; pairing $j$ with $N-j$ proves the sign.
The derivative is strictly negative on every fixed interior band at
late times, and $\int^\infty s^{-\alpha}dt=\infty$. Thus $z$ cannot
have two distinct accumulation values (that would require infinitely
many upward crossings of an interior band), and its limit cannot lie
in the interior. It tends to zero or one.

## Equal magnitudes repel generic paths

Write
$$
 W=\begin{pmatrix}x+y&P-Q\\ P+Q&x-y\end{pmatrix},\quad
 u=\sqrt{x^2+Q^2},\quad v=\sqrt{y^2+P^2}.
$$
Here $s=u+v$ and the signed smaller singular value is $u-v$, with
$h=|u-v|$. The planes $P=0$ and $Q=0$ are fixed spaces of symmetries
of the flow (transposition or transposition together with conjugation by
$\operatorname{diag}(1,-1)$). Smooth uniqueness on invertible matrices
therefore preserves the signs of both nonzero $P,Q$. The hypothesis
$|W_{12}(0)|\ne|W_{21}(0)|$ is precisely $P(0)Q(0)\ne0$.

Suppose $z\to1$. Write $c=x/u$, $b_1=y/v$ and
$A=\sum_{j=0}^{N-1}s^{\alpha(N-1-j)}h^{\alpha j}$.
The contributions of the ordinary loss to the logarithmic derivatives are
$$
\begin{aligned}
 (\log|P|)'_E&=\tfrac N{2v}(s^k-h^k)(1-x)c
             +[A-\tfrac N2(s^k+h^k)]b_1^2,\\
 (\log|Q|)'_E&=\tfrac1u[\tfrac N2(s^k+h^k)-A](1-x)c
              -\tfrac N{2u}(s^k-h^k)v b_1^2 .
\end{aligned}                                                    \tag{1}
$$
These follow by differentiating $P=v\sin\theta,Q=u\sin\phi$ in the
[signed-frame equations](deep-small-initialization.md#signed-singular-coordinates).
The entropy component changes the singular values only and keeps these
angles fixed. To bound (1) write $m=\min(u,v)=(s-h)/2$ and note
$uv=m\max(u,v)\asymp ms$.
Taylor's theorem on $h/s$ near one gives
$|s^k-h^k|\le C s^{k-1}m$ and
$|A-N(s^k+h^k)/2|\le C s^{k-2}m^2$.
For the second bound the two expressions agree through first order
at equality by symmetry and homogeneity.
Since $x=1+O(1/s)$ and $y=O(1/s)$, the first terms in both lines of
(1) are $O(s^{k-3})$ and the second terms are $O(s^{k-4})$.
These are $o(s^{-\alpha})$, including when $m$ is very small.

Let $S=(s+h)/2$ and $\eta=(s-h)/(s+h)$. For positive determinant,
consider $H=|P/Q|$; for negative determinant take $H=|Q/P|$.
For the entropy component the derivative of $\log H$ equals that of
$\log((s-h)/(s+h))$. Indeed the small and large combinations of singular
values are respectively $v,u$ or $u,v$, and the sines in $P,Q$ are
unchanged by the spectral entropy velocity. If
$f_1=s^{1-\alpha}\mu_1/\beta$, $f_2=h^{1-\alpha}\mu_2/\beta$, this
derivative is
$$
 \frac{f_1-f_2}{s-h}-\frac{f_1+f_2}{s+h}
 =\frac{S^{-\alpha}}{\beta}
   \left[\frac{\alpha(N-1)(N-2)}6+O_N(\eta)\right].
$$
For the expansion, the geometric weights at equality are uniform on
$0,\ldots,N-1$ with mean $M=(N-1)/2$ and variance
$V=(N^2-1)/12$. The derivative of their tilted mean $\mu_2$ in
$\log z$ is their variance and $\log z=-2\alpha\eta+O(\eta^3)$.
The constant in brackets is $\alpha(2V-M)$. Adding (1) leaves a
strictly positive lower bound $c_N s^{-\alpha}$ for $(\log H)'$
eventually. But $H\to0$ under the supposition $z\to1$: the larger
of $u,v$ tends to infinity with its sine tending in magnitude to one,
since $x,y$ are bounded, and the smaller is $o(s)$. This contradiction
rules out the equal case. Hence $z\to0$.

The normalized matrix now has zero diagonal and rank one at any limit
point, so exactly one off-diagonal position survives. The sign of
$P Q=(W_{21}^2-W_{12}^2)/4$ fixes the dominant position throughout.
The sign of $P$ is the sign of that entry. Thus the direction converges
to the signed coordinate matrix stated above. Since $J\sim bt$ and
$h^\alpha/s^\alpha\to0$, we also have $s^\alpha\sim bt$.

## The second singular value and the observed loss

For small $z$ on this path the normalized matrix is close to one of
the two coordinate axes just obtained. More precisely, both singular
pairs have diagonal overlaps $O(1/s)$. To see this take $W_{12}$ to
be the dominant entry (transposition covers the other case). The
off-diagonal entries of $WW^T$ and $W^TW$ are $O(s)$ since the
diagonals of $W$ are bounded, and their spectral gap is comparable to
$s^2$. The top left and top right singular directions are therefore
within $O(1/s)$ of the first and second coordinate axes respectively,
by the two-dimensional eigenvector equation. The second pair uses
the orthogonal directions. As $h=o(s)$, the identity
$W=s u_1v_1^T+h u_2v_2^T$ further gives
$sD(u_1v_1^T)\to\mathbf1$.

Write $X=s^\alpha$ and $Y_0=h^\alpha$, so $z=Y_0/X$. In the equation
for $X'$ the energy error is $O(1/s)$, and the entropy mean is
$N-1+O(z)$. For $Y_0'$ the energy error is $O(h/s^2)=O(z/s)$ and
$\mu_2=z(1+O(z))$. Thus
$$
 X'=\frac{\alpha}{\beta}(N-1)+O(z+1/s),\qquad
 Y_0'=\frac{\alpha}{\beta}z[1+O(z+1/s)] .
$$
In particular $t(\log Y_0)'\to1/(N-1)$, giving
$Y_0=t^{1/(N-1)+o(1)}$. Since $X\sim bt$ this makes
$(z+1/s)/X$ integrable at infinity. Subtracting
$(\log X)'/(N-1)$ from $(\log Y_0)'$ now gives an integrable
difference. The ratio $Y_0/X^{1/(N-1)}$ therefore tends to a finite
strictly positive number. This proves the finer power law for $h$.

Finally $B/s^k\to I$: in the singular frames the diagonal mobility
coefficients are $Ns^k,Nh^k$ and both off-diagonal coefficients are
$A\sim s^k$. A physical diagonal matrix tends in these frames to an
off-diagonal matrix, uniformly on the unit sphere of diagonal inputs.
Also $s^\alpha DY\to(N-1)\mathbf1$ since
$sD(u_1v_1^T)\to\mathbf1$, $D(u_2v_2^T)=O(1/s)$, and the second
entropy coefficient $h^{1-\alpha}\mu_2=O(h/s^\alpha)$.
For $b_1^*=s^2d$ we obtain the vector equation
$$
 (b_1^*)'=s^k\big[-(I+o(1))b_1^*+((N-1)/\beta)\mathbf1+o(1)\big].
$$
Here the scaling derivative $2s'/s$ divided by $s^k$ is $o(1)$ since
$|s'|=O(s^{1-\alpha})$. In the time coordinate $\int s^kdt\to\infty$,
the resulting linear equation is eventually strictly contracting.
The squared norm estimate, first for boundedness and then for distance
from the limiting constant solution, gives
$b_1^*\to((N-1)/\beta)\mathbf1$. This proves the claimed loss asymptotic.

## Sources and scope

Treviño established the saddle classification, forward existence and
generic unbounded supremum for $N>2$. His §12.4 asks separately about
divergence, loss, directions and rates. The entropy and balanced metric
are inputs from Menon and Yu and the deep-network literature. The proof
above identifies the width-two direction and both rates using that
specific loss. Known zero-temperature and sequential-limit clocks concern
a different order of limits. Searches on 27 November 2026 checked the
primary papers and upstream submissions. External priority and peer
review remain open. [Original questions](https://arxiv.org/html/2610.05551v1#S12.SS4) ·
[Menon and Yu](https://arxiv.org/abs/2509.09088) ·
[MAIS proposal](https://github.com/Math-for-AI-Safety/MAIS/issues/32)

A numerical replay uses the full four-entry equation at depths three,
four and five in both determinant components. At physical time $10^{10}$
the largest error in $s^\alpha/t$ was $7.2\times10^{-5}$ and the larger
error in the scaled diagonal residuals was below $1.7\times10^{-4}$
across the cases. The smaller-singular-value log slopes between $10^8$
and $10^{10}$ agreed with the predicted exponents to $0.00032$.
The ratio $\log h/\log t$ itself can still differ appreciably at those
times because its convergence retains the logarithm of the multiplicative
constant. The implementation stores the diagonal residuals separately and
uses a two-dimensional analytic singular frame. It compares against dense
SVD at moderate times and repeats runs with a second residual scaling.
[Full-flow numerical check](../examples/thermal_fixed_deep.py)

An independent internal reviewer tested whether an escaping product of
negative determinant could have asymptotically equal singular values.
In this case $u=(s-h)/2$ can be small, and the factors $1/u$ in (1)
could affect the comparison. The signed-frame calculation cancels the
leading loss terms before division. For the angular ratio $H=|Q/P|$
the entropy calculation leaves the strictly positive coefficient
$\alpha(N-1)(N-2)/6$ in the logarithmic derivative. This contradicts
$H\to0$ and rules out that escape direction. The reviewer also checked
the opposite determinant sign, the integrable error giving a positive
limiting coefficient for $h$, the diagonal asymptotic, and the six
physical-time replays.
