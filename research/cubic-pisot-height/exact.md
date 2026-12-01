# The exact coefficient-box count for cubic Pisot polynomials

Fix an integer \(H\ge1\). Among all \((2H+1)^3\) polynomials
\(P(X)=X^3-AX^2+bX+c\), with integer \(|A|,|b|,|c|\le H\), the number having one real root greater than one and both other roots strictly inside the open unit disk is
\[
 N(H)=\frac{7H^3+6H^2+11H}{6}.
\]
Exactly \(H^2\) counted polynomials are reducible. Consequently the number of degree-three Pisot numbers whose minimal polynomial has naive height at most \(H\) is \((7H^3+11H)/6\). The coefficient-box limiting density, with either convention, is \(7/48\).

The source is [ericf's question, degree three](https://mathoverflow.net/q/482736). [Akiyama, *Cubic Pisot units with finite beta expansions*, Lemma 1](https://math.tsukuba.ac.jp/~akiyama/papers/CubicP.pdf) and [Akiyama and Gjini, Theorem 4.2](https://math.tsukuba.ac.jp/~akiyama/papers/72-127-1-PB.pdf) give a complete cubic Pisot criterion. [Akiyama and Pethő, 2014](https://math.tsukuba.ac.jp/~akiyama/papers/02AkyPeth17-12_revised.pdf) count by trace, a different height condition. We evaluate the criterion in the symmetric coefficient box and allow the reducible boundary in the initial count.

## Slicing the coefficient box

Write \(s=\max(1,|c|)\). We use the three strict signs \(P(-1)<0,P(1)<0,P(s)<0\). For a counted polynomial, factor \(P=(X-r)Q\) at the exceptional root. The remaining monic real quadratic is positive at all real \(|x|\ge1\), and \(|c|=r|Q(0)|<r\), giving the three signs. Conversely \(P(s)<0\) supplies a real root \(r>s\). For the complementary quadratic, \(Q(1)>0,Q(-1)>0\) and \(|Q(0)|<1\). Nonreal roots have squared modulus \(Q(0)<1\). For two real roots the sign conditions put both in \((-1,1)\) or both on the same exterior side, and the exterior cases contradict \(|Q(0)|<1\).

For \(c=k\ge0\), the signs at \(\pm1\) require
\[
 k-A\le b\le A-k-2.
\]
This is nonempty only when \(A\ge k+1\), and then it lies inside \([-H,H]\). If \(k\ge1\), the third sign asks for \(b+1<k(A-k)\), which follows from \(b+1\le A-k-1\). For \(k=0\) the third sign repeats the second. Thus the number from \(c\ge0\) is \(\sum_{A=1}^H\sum_{k=0}^{A-1}(2(A-k)-1)=\sum_{A=1}^H A^2\).

For \(c=-k\), \(1\le k\le H\), the exact interval on \(b\), before clipping to \([-H,H]\), is
\[
 -A-k\le b\le\min(A+k-2,k(A-k)).
\]
Indeed the third sign reads \(b-1<k(A-k)\). When \(A\le k-2\), the lower endpoint exceeds \(k(A-k)\): writing \(A=k-m\) gives a difference of \((k+1)m-2k>0\) for \(m\ge2\). When \(A=k+m\) with \(m\ge2\), \(km-(A+k-2)=(k-1)(m-2)\ge0\), so the linear upper bound is active. The three intermediate values of \(A\) give the following counts after clipping:

| \(A\) | Range of \(k\) | Number of \(b\) |
|---|---|---|
| \(k-1\) | \(1\le k\le H\) | \(\min(H,2k-1)-k+1\) |
| \(k\) | \(1\le k\le H\) | \(\min(H,2k)+1\) |
| \(k+1\) | \(1\le k\le H-1\) | \(\min(H,2k+1)+k+1\) |

The table follows by taking the upper endpoints \(-k,0,k\), respectively; it includes \(k=1\). For the remaining pairs \(1\le k\le A-2,\ A\le H\), put \(u=A+k\). The count is
\[
 (2H+1)-(H-u)_+-(H+2-u)_+,
 \qquad v_+=\max(v,0).
\]
Here the two subtractions are the deficits at the lower and upper ends of \([-u,u-2]\).

## Summing the boundary corrections

For integers \(j\), define
\[
 T(j)=\sum_{k\ge1}(j-2k)_+,\qquad
 D(j)=\sum_{k\ge1}\sum_{A\ge k+2}(j-A-k)_+.
\]
The three rows of the table sum to
\(3H^2+H-1-T(H+1)-T(H)-T(H-1)\), by substituting \(\min(H,v)=H-(H-v)_+\). There are \((H-1)(H-2)/2\) remaining pairs, including the empty cases \(H=1,2\), and their two deficits sum to \(D(H)+D(H+2)\). Removing the upper cutoff \(A\le H\) in these deficits is valid since \(A\ge H+1\) and \(k\ge1\) imply \(A+k\ge H+2\).

The ordinary generating functions in \(j\ge0\) are
\[
 T(z)=\frac{z^3}{(1-z)^2(1-z^2)},\qquad D(z)=\frac{z^5}{(1-z)^3(1-z^2)}.
\]
They follow by summing the geometric series for \(k\ge1\), for \(A-k-2\ge0\) in the second expression, and using \(\sum_{m\ge1} m z^m=z/(1-z)^2\). The total deficit has generating function
\[
 (z+1+z^{-1})T(z)+(1+z^{-2})D(z)=\frac{z^2}{(1-z)^4}.
\]
The shifted series have no initial corrections because \(T(0),T(1),D(0),D(1)\) vanish. Its \(H\)-th coefficient is \(\binom{H+1}{3}\). Combining the pieces gives
\[
 N(H)=\frac{H(H+1)(2H+1)}6+3H^2+H-1+
 (2H+1)\frac{(H-1)(H-2)}2-\binom{H+1}3
 =\frac{7H^3+6H^2+11H}6.
\]
Finally a reducible monic cubic has an integer root. With \(c\ne0\) any such root must be the exceptional root, and the monic integral quadratic quotient would have nonzero integer constant term of modulus less than one. Thus the reducible cases are precisely \(c=0\). Their number is \(\sum_{A=1}^H(2A-1)=H^2\).

## Verification and scope

The integer bound in the source is strict. For an integer bound $M$ use $H=M-1$. [Marcus M’s answer](https://mathoverflow.net/a/483105) gives the general limiting random-polynomial argument. The finite formula here addresses degree three. Its historical priority is unconfirmed.

Two independent internal reviews checked the limiting volume and the exact boundary terms. The [replay](check_exact.py) compares the three signs with a Cayley-transform cubic test on all 1,771,561 coefficient triples in the height-60 box and checks the formula at each smaller positive height. At height 60 there are 255,710 qualifying polynomials, of which 252,110 are irreducible. Run `python3 check_exact.py` to reproduce this comparison. The [direct counter](count.py) accepts a list of integer heights.
