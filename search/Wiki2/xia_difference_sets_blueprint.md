# The supplementary difference sets of Xia, Xia, Seberry and Zuo at primes $q\equiv3\pmod 8$: blueprint

**Status.** Known theorem. This is a written proof, arranged for formalization, of Theorem 6 of Xia, Xia, Seberry and Zuo together with the remark on even multiplicities before their Theorem 7, restricted to prime $q$. Nothing here is new. [Xia, Xia, Seberry, Zuo, *A new method for constructing T-matrices*, Australas. J. Combin. 32 (2005) 61–78](https://ajc.maths.uq.edu.au/pdf/32/ajc_v32_p061.pdf) · [University of Wollongong preprint](https://documents.uow.edu.au/~jennie/WEBPDF/2005_11.pdf) The errata below were read from the preprint, whose equation and theorem numbering this file uses; the typeset journal PDF could not be text-extracted, so whether every misprint also appears there is unchecked.

**Theorem.** Let $q$ be a prime with $q\equiv3\pmod 8$. There are four subsets $D_0,\dots,D_3$ of $G=\mathbf Z/q\times\mathbf Z/q$ such that

1. $|D_i|=q(q-1)/2$ for every $i$;
2. every $x\in G$ lies in an even number of the $D_i$;
3. for every $s\ne0$ in $G$, $\sum_i\#\{x : x\in D_i,\ x+s\in D_i\}=q(q-2)$.

This is exactly `HadamardAllModuli.XiaDifferenceSets`. Lemmas 1–12 and the Theorem are Lean declarations; the names are given in brackets, and that chain is formalized with the standard axioms only (see the last section). Three passages are *not* formalized and are marked as such: Corollary 8.1, the remark identifying $\kappa$ with a discrete logarithm, and the section on the paper's own chain (errata and labelling rule), which rests on the exact replay for $q\le83$.

**What is taken from the paper and what is not.** The sets are those of equation (36). The half-line calculus (Lemmas 2–4) is the content of the paper's Lemma 1 and Lemma 2, proved here from scratch. The paper then evaluates the remaining term through Theorem 1 (the $(q;x,0,y,y)$-partition with its identity (6), which cites reference [16]) and Theorem 3 (the octic multiplication table (29), proved in one case out of many, "the rest is similar"). The proof below needs neither (6) nor (29) nor the numbers $x,y$ with $q=x^2+2y^2$: the only arithmetic input is the orthogonality relation of Lemma 6, which gives the two quadratic identities of Lemma 8. The identity cited from [16] is the special case $z=1$ of Lemma 8 (Corollary 8.1; the translation into the sets $X_i$ is written out there but not formalized, since the chain does not use it). So no "similar" case of the paper remains in the chain.

## Conventions

$q=8m+3$ is prime, $F=\mathbf Z/q$, $s=(q-1)/2=4m+1$, and $\chi$ is the quadratic character of $F$ with $\chi(0)=0$. Write $S=\{\chi=1\}$ and $N=\{\chi=-1\}$.

$K=F[i]$ with $i^2=-1$ is the set of $x=x_1+x_2i$, $x_1,x_2\in F$. For $x,z\in K$ put $\det(x,z)=x_1z_2-x_2z_1$ and $\mathrm N(x)=x_1^2+x_2^2$. The map $x\mapsto(x_1,x_2)$ identifies $(K,+)$ with $G$.

A *half-line set* is a finite set $D$ of nonzero vectors of an $F$-vector space with $tD\subseteq D$ for all $t\in S$. A *cone* is a finite set of nonzero vectors stable under all nonzero scalars. For a set $D$ and a vector $w$ put $N_D(w)=\#\{x\in D: x+w\in D\}$.

## The quadratic character

**Lemma 1** [`chi_neg`, `card_nonsquares`, `two_half_add_one`, `chi_inv_eq_one`]. (a) $\chi(-t)=-\chi(t)$ for all $t$. (b) $|S|=|N|=s$. (c) If $t\in S$ then $t^{-1}\in S$.

*Proof.* (a) $\chi(-1)=-1$ because $q\equiv3\pmod4$, and $\chi$ is multiplicative. (b) By (a), $t\mapsto-t$ is a bijection $S\to N$, and $S\cup N=F\setminus\{0\}$ has $q-1$ elements. (c) $\chi(t)\chi(t^{-1})=\chi(1)=1$. $\square$

Only $q\equiv3\pmod4$ is used in Lemmas 1–4.

## Half-line calculus

In Lemmas 2–4, $V$ is an $F$-vector space, $D\subseteq V$ a half-line set, $z\ne0$ a vector, and $\lambda:V\to F$ a linear functional with $\lambda(z)=0$ whose kernel is $Fz$. Put $k_t=\#\{x\in D:\lambda(x)=t\}$.

**Lemma 2** [`shiftCount_smul_of_ne_zero`]. $N_D(cz)=N_D(z)$ for every $c\ne0$.

*Proof.* For $t\in S$ and any $w$, the map $x\mapsto tx$ sends $\{x\in D:x+w\in D\}$ injectively into $\{x\in D:x+tw\in D\}$; applying this also to $t^{-1}$ and $tw$ (Lemma 1c) gives $N_D(tw)=N_D(w)$. The map $x\mapsto x+w$ sends $\{x\in D:x+w\in D\}$ injectively into $\{y\in D:y-w\in D\}$, and the same with $-w$ gives $N_D(-w)=N_D(w)$. By Lemma 1a every $c\ne0$ is $t$ or $-t$ with $t\in S$. $\square$

**Lemma 3** [`sum_shiftCount_add_card`, `sum_comp_fiber`, `fiber_of_chi_one`, `fiber_of_chi_neg_one`, `fiber_zero`].

(a) $\sum_{c\ne0}N_D(cz)+|D|=\sum_{x\in D}k_{\lambda(x)}=\sum_{t\in F}k_t^2$.

(b) $k_t=k_1$ for $t\in S$ and $k_t=k_{-1}$ for $t\in N$.

(c) $k_0=s\,n_0$, where $n_0=[z\in D]+[-z\in D]\in\{0,1,2\}$.

*Proof.* (a) Fix $x\in D$. The map $c\mapsto x+cz$ is a bijection from $\{c\ne0:x+cz\in D\}$ onto $\{y\in D:y\ne x,\ \lambda(y)=\lambda(x)\}$: it is injective because $z\ne0$; its values satisfy $\lambda(x+cz)=\lambda(x)$ and differ from $x$; and if $y\in D$, $y\ne x$, $\lambda(y)=\lambda(x)$, then $y-x\in\ker\lambda=Fz$, say $y=x+cz$ with $c\ne0$. The target has $k_{\lambda(x)}-1$ elements. Summing over $x\in D$ and exchanging the two summations on the left gives the first equality; grouping the $x$ by the value of $\lambda$ gives the second.

(b) For $u\in S$, $x\mapsto ux$ maps $\{x\in D:\lambda(x)=t\}$ injectively into $\{x\in D:\lambda(x)=ut\}$, and $u^{-1}\in S$ gives the reverse inequality. Take $t=1$, and take $t=-1$ with $u=-t'$ for $t'\in N$.

(c) A point of $D$ with $\lambda=0$ is $cz$ with $c\ne0$. If $c\in S$, then $cz\in D$ if and only if $z\in D$ (apply $c$ and $c^{-1}$). If $c\in N$, then $-c\in S$ and $cz=(-c)(-z)$, so $cz\in D$ if and only if $-z\in D$. The map $c\mapsto cz$ is injective and $|S|=|N|=s$. $\square$

**Lemma 4** [`four_mul_shiftCount`]. Assume in addition $|D|=qs$ (that is, $D$ consists of $q$ half-lines). Let $d=k_1-k_{-1}$. Then
$$\sum_{x\in D}\chi(\lambda(x))=s\,d,\qquad 4N_D(z)=q^2-2q+q\,n_0(n_0-2)+d^2 .$$

*Proof.* By Lemma 3b, $\sum_{x\in D}\chi(\lambda(x))=\sum_t k_t\chi(t)=s k_1-s k_{-1}$. By Lemma 2 and Lemma 3, with $a=k_1$, $b=k_{-1}$,
$$(q-1)N_D(z)+qs=s^2n_0^2+s a^2+s b^2,\qquad qs=|D|=\sum_tk_t=s n_0+sa+sb .$$
Divide by $s$ and use $q-1=2s$: $2N_D(z)+q=s n_0^2+a^2+b^2$ and $a+b=q-n_0$. Hence
$$4N_D(z)=2sn_0^2+(a+b)^2+(a-b)^2-2q=(q-1)n_0^2+(q-n_0)^2+d^2-2q=q^2-2q+q\,n_0(n_0-2)+d^2.\ \square$$

Note that $n_0(n_0-2)=-1$ when exactly one half of the line $Fz$ lies in $D$ and $0$ otherwise. In Lean the number $d$ is existentially quantified; it is determined by $s\,d=\sum_{x\in D}\chi(\lambda(x))$.

*Relation to the paper.* The paper's Lemma 1 (i)–(iii) and Lemma 2 (31) are this count split according to pairs of half-lines. They are not used here; the script checks them (with one corrected hypothesis, see below) and checks Lemma 4 at every $z$.

## Octic classes

**Lemma 5** [`nonresidue`, `card_K`, `pow_E_of_chi_one`, `zeta_pow_four`, `zeta_primitive`, `exists_index`, `kappa_mul`, `kappa_smul`, `kappa_neg`, `kappa_smul_neg`, `kappa_gen`, `card_cls`]. $K$ is a field with $q^2$ elements. Put $e=(q^2-1)/8=(4m+1)(2m+1)$, $\theta(x)=x^e$ and $\zeta=\theta(1+i)$. There is a unique map $\kappa:K\setminus\{0\}\to\mathbf Z/8$ with $\theta(x)=\zeta^{\kappa(x)}$, and

(a) $\kappa(xy)=\kappa(x)+\kappa(y)$;

(b) $\kappa(tx)=\kappa(x)$ for $t\in S$, $\kappa(-x)=\kappa(x)+4$, hence $\kappa(tx)=\kappa(x)+4$ for $t\in N$;

(c) $\kappa(1+i)=1$;

(d) the classes $C_j=\{x\ne0:\kappa(x)=j\}$ partition $K\setminus\{0\}$, multiplication by $a\ne0$ maps $C_j$ bijectively onto $C_{j+\kappa(a)}$, and $|C_j|=e$ for every $j$.

*Proof.* $K$ is a field because $-1$ is not a square in $F$, so $\mathrm N(x)\ne0$ for $x\ne0$ and $x^{-1}=\bar x/\mathrm N(x)$. The number $e$ is odd and $2e=(q-1)(2m+1)$. If $t=u^2\in S$ then $t^e=(u^{q-1})^{2m+1}=1$. Since $(1+i)^4=-4$ and $4=2^2\in S$, $\zeta^4=(-4)^e=-4^e=-1\ne1$, so $\zeta$ has order exactly $8$. For $x\ne0$, $\theta(x)^8=x^{q^2-1}=1$; the eight powers of $\zeta$ are distinct roots of $X^8-1$, which has at most eight roots in a field, so $\theta(x)=\zeta^{j}$ for exactly one $j\in\mathbf Z/8$. (a) holds because $\theta$ is multiplicative. (b) $\theta(tx)=t^e\theta(x)=\theta(x)$ for $t\in S$, and $\theta(-x)=-\theta(x)=\zeta^4\theta(x)$ because $e$ is odd; a non-square is $-t$ with $t\in S$. (c) is the definition of $\zeta$. (d) follows from (a); taking $a=1+i$ shows that all classes have the same size, and the eight sizes add up to $q^2-1=8e$. $\square$

Remark (not formalized, not used). $\kappa$ is a surjective homomorphism from the cyclic group $K^\times$ onto $\mathbf Z/8$, hence the discrete logarithm modulo $8$ with respect to some primitive element $g$; so the $C_j$ are the octic cyclotomic classes $C_j=g^jC_0$ of the paper in one of their four labellings. $C_j\cup C_{j+4}$ is a cone made of $2m+1$ punctured lines, and by (b) each of these lines has one half in $C_j$ and the other in $C_{j+4}$.

The form $\det$ is bilinear and alternating, $\det(ax,az)=\mathrm N(a)\det(x,z)$ [`det_mul`], and if $z\ne0$ and $\det(x,z)=0$ then $x\in Fz$ [`eq_smul_of_det_eq_zero`]. So $\lambda=\det(\cdot,z)$ satisfies the hypotheses of Lemmas 2–4.

**Lemma 6** [`sum_chi_det_mul`, `sum_chi_det_sq`]. (a) If $\det(x,y)\ne0$ then $\sum_{z\in K}\chi(\det(x,z))\chi(\det(y,z))=0$. (b) If $x\ne0$ then $\sum_{z\in K}\chi(\det(x,z))^2=q(q-1)$.

*Proof.* If $\det(x,y)\ne0$, the map $z\mapsto(\det(x,z),\det(y,z))$ is a bijection $K\to F\times F$ with inverse $(u,v)\mapsto\det(x,y)^{-1}(uy-vx)$; this uses $\det(x,z)\,y-\det(y,z)\,x=\det(x,y)\,z$. So the sum in (a) is $\bigl(\sum_u\chi(u)\bigr)^2=0$. For (b) take $y=ix$, for which $\det(x,ix)=\mathrm N(x)\ne0$; the sum becomes $\sum_{u,v}\chi(u)^2=q(q-1)$. $\square$

**Lemma 7** [`W_add_four`, `W_mul`, `R_mul`, `R_eq_one`, `sum_R`]. Put $W_j(z)=\sum_{x\in C_j}\chi(\det(x,z))$ and $R_d(z)=\sum_{j\in\mathbf Z/8}W_j(z)W_{j+d}(z)$.

(a) $W_{j+4}(z)=-W_j(z)$.

(b) $W_{j+\kappa(a)}(az)=\chi(\mathrm N(a))\,W_j(z)$ for $a\ne0$.

(c) $R_d(az)=R_d(z)$ for $a\ne0$. Hence $R_d(z)=R_d(1)$ for all $z\ne0$, and $\sum_{z\in K}R_d(z)=(q^2-1)R_d(1)$.

*Proof.* (a) $x\mapsto-x$ is a bijection $C_j\to C_{j+4}$ (Lemma 5b) and $\chi(\det(-x,z))=-\chi(\det(x,z))$ (Lemma 1a). (b) $x\mapsto ax$ is a bijection $C_j\to C_{j+\kappa(a)}$ and $\det(ax,az)=\mathrm N(a)\det(x,z)$. (c) Reindex the sum over $j$ by $j\mapsto j+\kappa(a)$ and use (b) twice with $\chi(\mathrm N(a))^2=1$. Finally $W_j(0)=0$, so $R_d(0)=0$. $\square$

**Lemma 8** [`sum_W_sq`, `sum_W_adjacent`]. For every $z\ne0$,
$$\textstyle\sum_{j\in\mathbf Z/8}W_j(z)^2=s\,q(q-1)=2qs^2,\qquad \sum_{j\in\mathbf Z/8}W_j(z)W_{j+1}(z)=0 .$$

*Proof.* Exchanging summations [`sum_R_eq`],
$$\sum_{z\in K}R_d(z)=\sum_{j}\sum_{x\in C_j}\sum_{y\in C_{j+d}}O(x,y),\qquad O(x,y)=\sum_{z\in K}\chi(\det(x,z))\chi(\det(y,z)).$$
If $x,y\ne0$ and $\det(x,y)=0$, then $y=cx$ with $c\ne0$, and $\kappa(y)-\kappa(x)\in\{0,4\}$ by Lemma 5b [`kappa_of_det_eq_zero`].

For $d=1$ this never happens, so every $O(x,y)$ vanishes by Lemma 6a, $(q^2-1)R_1(1)=0$, and $R_1(z)=R_1(1)=0$ by Lemma 7c.

For $d=0$ fix $x\in C_j$. The $y\in C_j$ with $\det(x,y)=0$ are exactly the $s$ points $y=tx$, $t\in S$, and for these $O(x,tx)=\sum_z\chi(\det(x,z))\chi(t\det(x,z))=q(q-1)$ by Lemma 6b. All other $y\in C_j$ give $0$. So $\sum_zR_0(z)=(q^2-1)\,s\,q(q-1)$ and $R_0(z)=R_0(1)=s\,q(q-1)$. $\square$

**Corollary 8.1** (the identity cited from [16], and a refinement of (3); written proof only, no Lean declaration, not used below). Let $X_1,\dots,X_8\subseteq F$ be read off the classes as in the paper: $X_{2c+1}$ (resp. $X_{2c+2}$) is the set of $\gamma$ such that the half-line $\{\eta i+\gamma\eta:\eta\in S\}$ (resp. $\eta\in N$) lies in $C_c$, $c=0,1,2,3$. Since $\det(x,1)=-x_2$, $W_c(1)=-s(|X_{2c+1}|-|X_{2c+2}|)$. Lemma 8 and Lemma 7a give
$$\sum_{c=0}^{3}(|X_{2c+1}|-|X_{2c+2}|)^2=q,$$
and, with $u_c=|X_{2c+1}|-|X_{2c+2}|$, $u_0u_1+u_1u_2+u_2u_3-u_3u_0=0$. Granting the paper's (13) and (19), which are not reproved here ($u_0=0$, and $u_2$ is odd because $|X_5|+|X_6|=2m+1$), this gives $u_3=-u_1$: not only $\{|X_7|,|X_8|\}=\{|X_3|,|X_4|\}$ as in (3), but $|X_7|=|X_4|$ and $|X_8|=|X_3|$. The script confirms both displayed identities and this refinement for $q\le83$.

## The four sets

**Lemma 9** [`exists_cone`, `exists_lines`]. If $A$ is a cone and $k(q-1)\le|A|$, then $A$ contains a cone with exactly $k(q-1)$ elements.

*Proof.* Induction on $k$. Given a subcone $H$ with $k(q-1)$ elements and $(k+1)(q-1)\le|A|$, pick $x\in A\setminus H$. The punctured line $O=\{cx:c\ne0\}$ has $q-1$ elements, lies in $A$, and is disjoint from $H$ (if $cx\in H$ then $x=c^{-1}(cx)\in H$). Take $H\cup O$. $\square$

**Construction** (equation (36) of the paper) [`sets`]. For $j=0,1,2,3$ the set $Q_j=C_j\cup C_{j+4}$ is a cone with $2e=(2m+1)(q-1)$ elements. Choose cones $H_j\subseteq Q_j$ with $|H_j|=m(q-1)$ (Lemma 9); any choice works [`sets_spec`]. Put
$$\begin{aligned}
D_0&=H_3\cup C_0\cup C_1\cup C_2, & D_1&=H_0\cup(Q_1\setminus H_1)\cup H_2\cup C_3,\\
D_2&=H_1\cup C_2\cup C_3\cup C_4, & D_3&=(Q_0\setminus H_0)\cup H_2\cup H_3\cup C_5 .
\end{aligned}$$
Each $D_i$ is a disjoint union $P_i\sqcup U_i$ of a cone $P_i$ and a union of classes $U_i$, with $U_0=C_0\cup C_1\cup C_2$, $U_1=C_3$, $U_2=C_2\cup C_3\cup C_4$, $U_3=C_5$.

**Lemma 10** [`piece0`, `piece1`, `piece2`, `piece3`, first components; `card_three`]. $|D_i|=qs=q(q-1)/2$.

*Proof.* The pieces lie in different classes, so the unions are disjoint. $|D_0|=|D_2|=m(q-1)+3e=(4m+1)(2m+6m+3)=qs$, and $|D_1|=|D_3|=m(q-1)+\bigl(2e-m(q-1)\bigr)+m(q-1)+e=m(q-1)+3e$. $\square$

**Lemma 11** [`mem_sets`, `side`, `halves_sets`, `memB_spec`]. (i) Every $x\in K$ lies in an even number of the $D_i$. (ii) For every $z\ne0$ exactly two indices $i$ have exactly one of $z,-z$ in $D_i$; equivalently $\sum_i n_0^i(n_0^i-2)=-2$, where $n_0^i=[z\in D_i]+[-z\in D_i]$.

*Proof.* $0$ lies in no $D_i$. Let $x\ne0$, $k=\kappa(x)$, and let $h\in\{0,1\}$ record whether $x$ lies in the chosen family $H_{k\bmod 4}$; it lies in no other $H_j$. Membership of $x$ in $(D_0,D_1,D_2,D_3)$ is

| $k$ | $D_0$ | $D_1$ | $D_2$ | $D_3$ | number |
|---|---|---|---|---|---|
| 0 | 1 | $h$ | 0 | $1-h$ | 2 |
| 4 | 0 | $h$ | 1 | $1-h$ | 2 |
| 1 | 1 | $1-h$ | $h$ | 0 | 2 |
| 5 | 0 | $1-h$ | $h$ | 1 | 2 |
| 2 | 1 | $h$ | 1 | $h$ | $2+2h$ |
| 6 | 0 | $h$ | 0 | $h$ | $2h$ |
| 3 | $h$ | 1 | 1 | $h$ | $2+2h$ |
| 7 | $h$ | 0 | 0 | $h$ | $2h$ |

which proves (i). The points $z$ and $-z$ have indices $k$ and $k+4$ and the same $h$ (the $H_j$ are cones), so $(n_0^0,n_0^1,n_0^2,n_0^3)$ is the sum of two rows: $(1,2h,1,2-2h)$ for $k\in\{0,4\}$, $(1,2-2h,2h,1)$ for $\{1,5\}$, $(1,2h,1,2h)$ for $\{2,6\}$, $(2h,1,1,2h)$ for $\{3,7\}$. In each case exactly two entries equal $1$. In Lean the table is a `decide` over $\mathbf Z/8$ and four Booleans. $\square$

**Lemma 12** [`IsCone.sum_eq_zero`, `piece`]. For $z\ne0$ let $d_i$ be the number of Lemma 4 for $D=D_i$, $\lambda=\det(\cdot,z)$. Then
$$s\,d_0=W_0+W_1+W_2,\quad s\,d_1=W_3,\quad s\,d_2=W_2+W_3+W_4,\quad s\,d_3=W_5\qquad(W_j=W_j(z)).$$

*Proof.* $s\,d_i=\sum_{x\in D_i}\chi(\det(x,z))$ by Lemma 4. The part of the sum over the cone $P_i$ vanishes, because $x\mapsto-x$ permutes $P_i$ and changes the sign of each term (Lemma 1a). The rest is the sum over the classes in $U_i$. $\square$

**Proof of the Theorem** [`sum_sq_eq`, `sets_spec`, `exists_sets`, `xia_sets`]. Each $D_i$ is a half-line set with $qs$ elements (Lemma 5b, Lemma 10), so Lemma 4 applies with $\lambda=\det(\cdot,z)$ for every $z\ne0$:
$$4\sum_iN_{D_i}(z)=4(q^2-2q)+q\sum_in_0^i(n_0^i-2)+\sum_id_i^2=4(q^2-2q)-2q+\sum_id_i^2$$
by Lemma 11(ii). By Lemma 12 and Lemma 7a ($W_4=-W_0$, $W_5=-W_1$, $W_6=-W_2$, $W_7=-W_3$),
$$s^2\sum_id_i^2=(W_0+W_1+W_2)^2+W_3^2+(W_2+W_3-W_0)^2+W_1^2
=2\sum_{j=0}^3W_j^2+2(W_0W_1+W_1W_2+W_2W_3-W_3W_0),$$
and the right-hand side is $\sum_{j\in\mathbf Z/8}W_j^2+\sum_{j\in\mathbf Z/8}W_jW_{j+1}=2qs^2+0$ by Lemma 8. So $\sum_id_i^2=2q$ and $\sum_iN_{D_i}(z)=q^2-2q=q(q-2)$. Together with Lemma 10 and Lemma 11(i) this proves the three properties for the subsets $D_i$ of $K$. The additive bijection $x\mapsto(x_1,x_2)$ from $K$ to $\mathbf Z/q\times\mathbf Z/q$ carries them to subsets of $G$ with the same three properties [`coords`, `coords_symm_add`]. $\square$

The case $q=3$ ($m=0$) is covered: the $H_j$ are empty and each octic class is a single point.

## The paper's own chain, as replayed (not formalized)

Everything in this section is established by the exact replay `search/Wiki2/xia_difference_sets_check.py`, not by Lean, and only for the primes it runs: $q=3,11,19,43,59,67,83$ by default (one-off runs with the same code also passed at $107$, $131$, $139$). Where an argument valid for all $q$ is known it is given.

For each prime and each of the four labellings of the octic classes that arise from changing the primitive element ($C_j\mapsto C_{kj}$, $k\in\{1,3,5,7\}$) the script checks Lemma 1 (i)–(iii) for every pair of half-lines, the cardinalities (2)–(4), the partition (5), the identity from [16], the identity (6) with the matrix $M$ as printed, the table (29) for all $0\le i\le j\le7$, Lemma 2 (31) for random admissible $(A,B)$, the four $\Delta D_i$ formulas in the proof of Theorem 6, the three clauses of `XiaDifferenceSets` literally, and Lemmas 4, 8, 11(ii), 12 above at every $z$. It also rebuilds the sets exactly as the Lean file does ($\zeta=(1+i)^e$, coordinates $(x_1,x_2)$, random lines) and checks the three clauses for those. The findings:

1. **(29), value of $\langle2,0\rangle$.** The printed $\langle2,0\rangle=m^2+m-\tfrac12(y^2-1)$ fails at every tested $q\ge11$. The value that holds is $m^2+2m-\tfrac12(y^2-1)$. This is forced for all $q$ by the other entries: row 2 of the table sums to $2\langle2,0\rangle+6m^2+2m+y^2$, which must equal $(2m+1)(4m+1)$. The paper's Example 2 prints $\langle2,0\rangle=3$ at $q=11$, the corrected value.
2. **(29), a table entry.** Row 1, column 7 is printed as $\langle0,7\rangle$, for which no value is given. The table holds when it is read as $\langle1,7\rangle$ and fails when it is read as $\langle0,1\rangle$, $\langle1,0\rangle$ or $\langle1,2\rangle$.
3. **(29), signs.** $\langle1,2\rangle$ and $\langle1,7\rangle$ involve $xy$, while (3)–(4) determine $x,y$ only up to sign. The table holds with $x=|X_5|-|X_6|$ and $y=|X_3|-|X_4|=|X_8|-|X_7|$, and fails with the opposite sign of $xy$. The paper's Example 2 has the sign the wrong way round: it takes $x=3$ and prints $\langle1,2\rangle=4$, $\langle1,7\rangle=1$, but its sets have $|X_5|-|X_6|=-3$, and multiplying its printed classes gives $\langle1,2\rangle=1$, $\langle1,7\rangle=4$. (Those classes are generalized, not cyclotomic, as the paper says; they do satisfy the corrected table with $x=-3$, $y=1$.)
4. **Lemma 1 (iii), hypothesis.** The printed condition $i\ne j$ is not enough: for $j=i+8m+4$ the left side is $2\Delta E_i+\Delta(E_i,E_{i+8m+4})$, not the right side. The correct condition is $i\not\equiv j\pmod{8m+4}$ (distinct lines).
5. **The normalisations in the proof of Theorem 1 are incompatible.** The proof says "without loss of generality" twice, before (17)–(18) and before (20)–(23), after defining $X_5,X_6$ by (15)–(16) and $X_3,X_4,X_7,X_8$ by explicit formulas. These cannot hold together, for any $q$: $-1\in X_3$ with (20) puts $i-1$ in $C_1$, and $(i-1)^2=-2i$ with $-2$ a square then puts $i$ in $C_2$; but $0\in X_6$ with (17) puts the half-line $Ni$ in $C_2$, that is, $i\in C_6$. In the replay, in every labelling the six printed formulas hold only up to the swaps $X_5\leftrightarrow X_6$ and $(X_3,X_4,X_7,X_8)\to(X_7,X_8,X_3,X_4),(X_4,X_3,X_8,X_7),(X_8,X_7,X_4,X_3)$; when the formulas for $X_3,X_4,X_7,X_8$ are exact, (15) gives $X_6$ and (16) gives $X_5$. This is harmless once $X_1,\dots,X_8$ are *defined* by (10), (17), (20), (21) from the classes.
6. **Not needed.** (6), (29), the numbers $x,y$ and the citation of [16] are not needed for Theorem 6. This is a statement about the proof above, which is formalized.

**Labelling rule.** No particular primitive element or labelling is needed. For Theorem 6 this follows from the proof above, which uses only properties (a), (b), (d) of Lemma 5 and the existence of an element of index $1$, and these hold for the index with respect to any primitive element (this transfer to other labellings is not formalized); the Lean theorem `sets_spec` is stated for the labelling with $1+i\in C_1$ and for every admissible choice of lines. For (2)–(6) and the corrected (29) the statement "every labelling, provided the $X_i$ are read off the classes and $x,y$ carry the signs of item 3" is a replay result for the primes listed. In particular the loop over relabellings in `search/Wiki2/hadamard_all_moduli.py` (`xia_multiplier`) succeeds at its first candidate.

## Verification record

- Lean, every `#print axioms` line reading `[propext, Classical.choice, Quot.sound]`:
  `Unsolved/Papers/HadamardXiaHalfLines.lean` (Lemmas 1–4), `Unsolved/Papers/HadamardXiaOctic.lean` (Lemmas 5–8), `Unsolved/Papers/HadamardXiaSets.lean` (Lemmas 9–12 and the Theorem: `sets_spec`, `xia_sets`), `Unsolved/Papers/HadamardXiaDifferenceSets.lean` (`xiaDifferenceSets : HadamardAllModuli.XiaDifferenceSets`). Build: `lake build Unsolved.Papers.HadamardXiaDifferenceSets`.
- Exact replay: `.venv/bin/python search/Wiki2/xia_difference_sets_check.py` (default bound 83; ends with `ALL CHECKS PASSED`).
- No step of Lemmas 1–12 or of the proof of the Theorem is left unjustified; each is a compiled Lean declaration. The unformalized passages are listed at the top.
- Internal adversarial review (27 November 2026, a separate reviewer given the statement, the paper, this file, the Lean files and the script, and asked to falsify). It rebuilt the modules, re-elaborated the four files from source, instantiated `xia_sets` at $q=3,11,19$, re-derived every lemma, recomputed the table of Lemma 11, and tested the theorem with an independent script written from the Lean definitions, including perturbed constructions that fail as they should. It found no error in the Lean chain or in Lemmas 1–12. Strongest objection: an earlier version of this file said that every lemma here is a Lean declaration, which was not true of Corollary 8.1, the labelling rule and the remark on $\kappa$. Disposition: those passages are now marked as not formalized, `sets_spec` was added so that "any choice of lines" is a stated theorem, errata items 3 and 5 were corrected (Example 2 conflict added; "three" normalisations replaced by the two-phrase description and an argument valid for all $q$), and the script now recomputes the table under the alternative readings of $\langle0,7\rangle$, checks the character sum of Lemma 4 on the whole of each $D_i$, and replays the Lean construction literally. Remaining gap: none in the formal chain; the errata are replay results for the listed primes except where an all-$q$ argument is given.
