# The exact first error in Boyd's Shallit-sequence formula

Let $a\ge2$ be an integer. The Shallit sequence in Boyd's 1993 paper starts at $u_0=a$, $u_1=a^2-1$ and has $u_{n+2}=\lfloor u_{n+1}^2/u_n\rfloor+1$. His equation (12) gives candidate coefficients
$$C(x)=\sum c_nx^n=\frac{a-x+(1-a)x^2+x^3}{1-ax+(a-1)x^3-x^4}.$$
Boyd observed experimentally an agreement measured by $2a$ terms. With the initial $a$ indexed by zero, **$u_n=c_n$ for $0\le n\le2a$ and $u_{2a+1}=c_{2a+1}+1$**. Thus there are $2a+1$ matching coefficients including the zeroth term. This includes $a=2$, where Boyd identifies a different, genuine degree-two recurrence. [Original paper, p. 338](https://doi.org/10.1093/oso/9780198536680.003.0025) · [Annotated paper, pp. 6–7](https://www.researchgate.net/publication/262181133_Linear_recurrence_relations_for_some_generalized_Pisot_sequences_-_annotated_with_corrections_and_additions)

## Four real roots

The [exact certificate](check.py) treats $2\le a<256$ directly. Below take $t=1/a\le1/256$. Write $D$ for the denominator and $P(z)=z^4-az^3+(a-1)z-1$. There are four roots $q=1/y>1>r>p>h>0$ in absolute value, with signed roots $q,p,-r,h$. Here $p,r>1-t$, $0<h,y<2t$. The explicit rational-polynomial enclosures used below are described in the certificate section.

By $C=((1-x^2)/D-1)/x$, partial fractions give $c_n=\sum_{P(z)=0} A_z z^n$ with $A_z=z^2(z^2-1)/P'(z)$. Define the positive constants
$$W_p=A_p(q-p)^2,\quad W_r=A_{-r}(q+r)^2,\quad W_h=-A_h(q-h)^2.$$
Their signs follow from the ordered roots. The centered quantities $w_n=c_{n+1}-qc_n$ and $K_n=c_{n+2}-2qc_{n+1}+q^2c_n$ satisfy
$$K_n=W_pp^n+W_r(-r)^n-W_hh^n,\qquad |w_n|\le(W_p+W_r+W_h)/(q-1)<2t.$$
At a matched window the quantity to test is
$$d_n=c_{n+2}-\frac{c_{n+1}^2}{c_n}=K_n-w_n^2/c_n.$$
The floor-plus-one update agrees exactly when $0<d_n\le1$. If $-1<d_n\le0$, it produces $c_{n+2}+1$. Since the genuine sequence increases from its two seeds, every matched denominator is at least $a$.

Dividing $P(z)=0$ by $z(z^2-1)$ gives $a=z+z^{-1}+1/(1-z^2)$. Taking the above amplitude ratio consequently gives
$$\frac{W_p}{W_r}=\left(\frac p r\right)^2 B,\quad
B=\frac{1+t(r+1/r)}{1-t(p+1/p)}
  \frac{1-yp}{1+yr}\frac{r+h}{p-h}.$$
The certificate proves
$$\log B-(2/t-1)\log(r/p)>2t^2,\qquad
\log B-(2/t+1)\log(r/p)<0.$$
It also gives $1/3<W_r<2/3$, $W_h<2t$, $W_pp^2+W_r r^2<1$ and the bound on $w_n$. The second logarithmic inequality is tight to lower orders: its left side starts with $-(32/3)t^3$.

## Locating the first disagreement

At $n=0,1$ the integer determinants $c_nc_{n+2}-c_{n+1}^2$ are $a-1$ and $2a-2$, respectively, both in $(0,c_n]$. At every index $n\ge2$ the positive amplitudes give $K_n\le W_pp^2+W_r r^2<1$.

For $n\le2a$, $r^n\ge (1-t)^{2/t}\ge1/16$, since the concavity of $\log(1-t)$ on $[0,1/2]$ gives $\log(1-t)\ge-2t\log2$. For even $2\le n\le2a-2$ the exact test gives $d_n>1/48-12t^3>0$ at a matched window. For odd $3\le n\le2a-3$, the positive pole outweighs the alternating pole by a factor at least $\exp(2t^2)>1+2t^2$. Therefore $d_n>t^2/24-16t^4-4t^3>0$. Induction now shows $u_n=c_n$ through output index $2a$. At the following input $n=2a-1$, the positive pole loses to the alternating pole by the second log inequality. Thus $d_n<0$, while $d_n>-2/3-2t-4t^3>-1$. This proves the claimed exact overshoot of the genuine sequence.

## Reproducing the uniform rational inequalities

For the three roots $p,-r,h$ use the polynomial $t(z^4-z-1)-z^3+z$. At $t=0$ the respective simple roots are $1,-1,0$ with derivatives $-2,-2,1$. For $y$ use $t(1-z^3-z^4)-z+z^3$ at its simple root 0 of derivative $-1$. Successively cancel the first five powers of $t$ by correcting the trial polynomial root by its residual term divided by the negative derivative. The code brackets each root between the resulting polynomial plus and minus a constant times $t^6$. It checks opposite residual signs at both endpoints for every $0<t\le1/256$. The resulting disjoint intervals and the degree of $P$ account for all four roots.

Every rational sign assertion is reduced to signs of numerator and denominator polynomials. For $f=t^j(b_0+b_1t+\cdots)$ with $b_0\ne0$, the code verifies $|b_0|>\sum_{k\ge1}|b_k|256^{-k}$. Interval substitution gives rational lower and upper bounds on $B$ and $r/p$. For the logarithms it uses consecutive alternating truncations of $\log(1+z)$ through degrees three and four for $z=B-1$, and through degrees one and two for $z=r/p-1$. The endpoints lie strictly between zero and one and the four approximating polynomials are increasing there. For the individual amplitudes the exact expressions used are
$$W_p=\frac{p^2(1-yp)}{(1-t(p+1/p))(y/t)(p-h)(p+r)},\quad
 W_r=\frac{r^2(1+yr)}{(1+t(r+1/r))(y/t)(r+h)(r+p)},$$
$$W_h=\frac{h^2(1-h^2)(1-yh)}{y(p-h)(h+r)}.$$
The proof requires only the upper bound obtained by replacing the two factors $1-h^2$ and $1-yh$ in the last numerator by one.

## Consequence for eventual recurrence order

For this family, any eventual homogeneous rational recurrence has order at least $(2-o(1))a$ as $a\to\infty$. This allows the recurrence to start at a different arbitrary index for each $a$.

Indeed the true ratios increase to a finite limit $L$. Successive increases are at most $1/u_{n+1}$, the initial ratio is $a-1/a$, and for $a\ge3$ the orbit at least doubles each step. Thus $0\le L-u_{n+1}/u_n\le2/u_{n+1}$, whence $u_n=C_0L^n+O(1)$ with $C_0>0$ (sum the resulting bounded errors in $u_n/L^n$; positivity of its limit also follows from the convergent product of $u_{n+1}/(Lu_n)=1-O(1/u_{n+1})$). At the first disagreement $u_{2a+1}/u_{2a}=q+(w_{2a}+1)/c_{2a}>q$. At the last matching output, taking $j=2a-1$ gives $L-q\le2/u_{j+1}+2t/u_j\le4(a-1)^{-2a+1}$.

If an eventual rational recurrence of order $d$ exists, $L$ is an algebraic integer of degree at most $d$ with every other conjugate of absolute value at most one. For clarity, the abelian group generated by all shifts of the recurrent integer tail injects into $\mathbb Z^d$ by taking the first $d$ entries. Its shift endomorphism has a monic integral annihilator of degree at most $d$. The rational tail series has a pole at $1/L$ and, after subtracting the leading geometric series, is analytic in the open unit disk by the bounded error. Thus the reciprocals of the other conjugates, which would also be poles, lie outside that disk. The minimal polynomial of $L$ and the monic integral quartic $P$ are coprime since $L>q$ and $q$ is its only root outside the unit disk. Bounding the factors of their nonzero integer resultant, using $q,L<2a$ for large $a$, gives
$$1\le (L-q)(3a)^{d+2}2^{3(d-1)}.$$
The factor $L-q$ is at most $4(a-1)^{-2a+1}$. Taking logarithms proves the lower bound. This consequence leaves open Boyd's conjectural nonrecurrence from $a=3$ onward.
