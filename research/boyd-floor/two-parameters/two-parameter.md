# The sharp transition between two recurrences in Boyd's floor family

For positive integers $a,k$ let $u_0=a$, $u_1=ka^2+1$ and $u_{n+2}=\lfloor u_{n+1}^2/u_n\rfloor$. Immediately after equation (13), Boyd suggested that the expected generating function should fail for large $k$ and that another recurrence should apply. The $F$ in his formula comes from (13). Cantor's 1976 E-sequence theorems use a different rounding convention. [Boyd's 1993 chapter, p. 338](https://doi.org/10.1093/oso/9780198536680.003.0025) · [Annotated chapter, p. 7](https://www.researchgate.net/publication/262181133_Linear_recurrence_relations_for_some_generalized_Pisot_sequences_-_annotated_with_corrections_and_additions) · [Cantor's paper](https://www.numdam.org/article/ASENS_1976_4_9_2_283_0.pdf)

Write
$$F_l=a+x-\sum_{j=3}^l x^j,\qquad D_l=1-kxF_l,\qquad G_l=F_l/D_l,$$
and set
$$K(a)=\left\lfloor(12a-9)/16\right\rfloor+
\mathbf1_{a\in\{4,6,7,10,14,18,22,26,30,34\}}.$$

**Theorem.** For every $a\ge5$, the true generating function is $G_6$ when $1\le k\le K(a)$ and $G_7$ when $k>K(a)$. Its minimal eventual homogeneous rational recurrence has order seven in the first case and eight in the second. In the latter case the first discrepancy from $G_6$ is at index 7, where its coefficient is one too large. For $a=4$ the expected formula $G_6$ holds precisely for $k=1,2,3$ and for $a=1,2,3$ it never holds. An alternative recurrence for the exceptional small-$a$ pairs is not asserted.

## A uniform recurrence for the rounding errors

For $l=6$ assume $a\ge4$, and for $l=7$ assume $a\ge5$. Since $D_l(0)>0$ and $D_l(1/(ka))<0$, there is a positive root $y<1/(ka)$. Indeed at $x=1/(ka)\le1/4$ the terms $x^4+\cdots+x^{l+1}$ sum to less than $x^2$. Put $q=1/y$, $h=ky$, $b=1/k$, so $y=hb$ and $0<h<1/a$, $0<b\le1$.

Write $D_l=(1-qx)R$ and $R=\sum_{i=0}^l r_i x^i$. Equating coefficients from the highest degree down gives
$$r_0=1,\quad r_1=h(1-\sum_{e=3}^l y^{e-1}),\quad r_i=-h\sum_{e=\max(3,i)}^l y^{e-i}\quad(2\le i\le l).$$
In particular $r_i<0$ for $i\ge2$. This uses the positive-feedback construction in the earlier $k=1$ proof with a different truncation for the order-seven family. [Single-parameter proof](../equation-13/degree-seven.md)

Define $w_j=[x^j]1/R$ and $d_n=(w_{n+2}-y w_{n+3})/h$. Set $m=12$ if $l=6$, $m=8$ if $l=7$, and $s=m+l$. The [exact polynomial certificate](check.py) proves the following inequalities simultaneously for every $0<h<1/4$ for $l=6$, or every $0<h<1/5$ for $l=7$, and for $0<b\le1$:
$$
 |w_j|<1/2\ (1\le j\le s+1),\qquad
 w_j>0\ (m+2-l\le j\le m+1),\qquad \sum_{j=0}^m w_j>0,
$$
$$0<d_j<15/16\quad(6\le j\le s+5).$$
It forms $w_0=1$ and $w_j=-\sum_{i=1}^{\min(j,l)}r_iw_{j-i}$ in $\mathbb Z[h,b]$. For each sign check it substitutes $h=H/[A(1+H)]$ and $b=B/(1+B)$ with $A=4$ or $5$. After multiplication by the positive denominators, all coefficients are nonnegative, with at least one nonzero in the top power of $B$. This last check includes $b=1$ by taking the top coefficient after clearing $(1+B)^{\deg_b}$. The checker performs these substitutions with univariate reversals and shifts in each coordinate. It verifies polynomial division by $h$ by multiplication.

Let $T=\sum_{j=0}^m w_j x^j$. The only possibly nonzero coefficients of $1-RT$ are in degrees $m+1$ through $s$. In degree $m+1$ its coefficient is $w_{m+1}>0$. Beyond that degree each contribution is $-r_iw_{j-i}>0$ since $2\le i\le l$ and $m+2-l\le j-i\le m$. Their sum is at most 1, because
$$R(1)T(1)=\frac{1-k(a+3-l)}{1-q} T(1)\ge0.$$
Here $F_l(1)=a+3-l$, and $k(a+3-l)\ge1$ throughout the corresponding parameter ranges. Multiplication by $RT$ gives a homogeneous recurrence with these positive weights and maximal lag $s$ for $w_j$ when $j>m$. Hence $|w_j|<1/2$ for all $j\ge1$ by induction from the finite checks. The same recurrence for $d_n$ at $n\ge s+6$ gives $0<d_n<15/16$ for every $n\ge6$.

Write $c_n=[x^n]G_l$. Since $G_l=(1/D_l-1)/(kx)$, we have $c_{n+1}-qc_n=w_{n+2}/k$. The coefficients are integers. Since $q>ka\ge4$, induction gives $c_n\ge a$ for all $n$. Therefore
$$\frac{c_{n+1}^2}{c_n}-c_{n+2}=d_n+\frac{w_{n+2}^2}{k^2 c_n}.$$
For every $n\ge6$ this lies strictly between 0 and $15/16+1/16=1$. Both candidate families obey all these floor updates on their respective parameter ranges.

## The deciding window and the exact boundary

The coefficients of $G_6$ and $G_7$ agree through index 6. At index 7 the $G_7$ coefficient is exactly one smaller, as is seen by subtracting the rational functions. In this paragraph use $c_n=[x^n]G_6$. The checker forms $c_0,\ldots,c_7$ from $D_6G_6=F_6$ in $\mathbb Z[a,k]$. The first two terms are the specified seeds. For each of the first five input windows, both $c_{n+1}^2-c_nc_{n+2}$ and its complement in $c_n$ have positive constant term and nonnegative coefficients after $a\mapsto a+4$, $k\mapsto k+1$. Thus all these floor updates hold for $a\ge4$, $k\ge1$. With $J=c_6^2-c_5c_7$, the same shifted-coefficient check gives $-c_5<J<c_5$. When $J\ge0$, the next true term is $c_7$. When $J<0$, it is $c_7-1$. Thereafter the appropriate candidate continues by the previous section for $a\ge5$; the $G_6$ continuation also applies at $a=4$ when $J\ge0$.

For $a\ge4$, the coefficients of $k^0$ through $k^4$ in $J$ are positive and that of $k^5$ is negative. The checker verifies this by the substitution $a\mapsto a+4$. Thus $J$ has exactly one positive real root in $k$ by Descartes' rule and has more than one sign only as it crosses that root. For $4\le a<36$ the checker evaluates directly at $K(a)$ and $K(a)+1$. For the four residue classes $a=36+r+4t$, $0\le r\le3$, one has $K(a)=K(36+r)+3t$. In each residue class the polynomials $J(a,K(a))$ and $-J(a,K(a)+1)$ have strictly positive constant and nonnegative remaining coefficients in $t$. Consequently for positive integral $k$, $J\ge0$ exactly when $k\le K(a)$.

Finally, $D_l+kxF_l=1$ proves there is no cancellation. Any eventual rational recurrence for $G_l$ has a denominator divisible by $D_l$ and the promised minimal order follows.

## Parameters one through three

For $a=1$ the true sequence is geometric with ratio $k+1$, so its reduced denominator has degree one. For $a=2,3$ the expected denominator $D_6$ has at least two distinct roots in $(0,1)$, because $D_6(0)>0$, $D_6(1/(ka))<0$ (the same geometric bound works even at $1/2$) and $D_6(1)=1-k(a-3)>0$. Both roots are genuine poles.

To see why this is impossible, the true ratios $u_{j+1}/u_j$ decrease to $L\ge ka\ge2$. The lower bound follows inductively since $u_1\ge ka u_0$ and the floor preserves the integer lower bound $ka u_{j+1}$. Each ratio decrease is less than $1/u_{j+1}$, so doubling gives $0\le u_{j+1}/u_j-L\le 2/u_{j+1}$. Thus $0\le u_{j+1}-L u_j\le1$, and summing after division by $L^{j+1}$ yields $u_j=C L^j+O(1)$ for some $C>0$. The generating series differs from $C/(1-Lx)$ by a series analytic in the open unit disk. This contradicts the two poles and finishes the classification of the expected formula.
