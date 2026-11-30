# The even terms of the modified Ulam sequence starting at 6

**Theorem.** For every odd integer $b>12$ coprime to 6, the even terms of $V(6,b)$ are precisely $6,2b,4b+6$. This is the starter-six assertion of [Kuca's Conjecture 4.1](https://arxiv.org/html/1804.09594). The proof uses a finite calculation with a uniform reduction in the parameter $b$.

Write $L=2b+3$. Define $A(i)=0$ for integers $i<0$, $A(0)=1$, and, for $i>0$, put
$$
 A(i)=[A(i-3)+A(i-b)+A(i-L)=1].
$$
Here brackets denote a truth value in $\{0,1\}$. Kuca's Theorem 4.1 and Corollary 4.1 give the claimed even terms through $6b$. Up to any first additional even term, the odd terms are precisely $b+2i$ with $A(i)=1$. Indeed an odd sum uses one odd and one even term, and subtraction of the three even terms gives the displayed lags. A nonnegative predecessor in this formula ensures the even summand is smaller than the candidate. This also proves agreement on the initial segment, starting at $b$.

An even candidate beyond $6b$ has the form $2b+2s$, with $s>2b$. A pair of set sites $i,j$ with $i+j=s$ gives an unordered representation. We prove there are at least two representations for every such candidate.

## A fixed width

Every interval of $L$ consecutive nonnegative sites of $A$ contains a one. The first interval contains zero as a site with value one. If a shift by one loses the last one, the departing left endpoint was set, every site in the overlap vanishes, and then the recurrence sets the new right endpoint.

For $s\ge112b$, consider two disjoint intervals of possible first sites, $I=[0,25b)$ and $J=[25b,56b)$. Write $B(i)=A(s-i)$. At the four vertices $i,i+3,i+b,i+L$ of an edge wholly in either interval, any three zeros force the fourth to be zero. This follows from the reflected recurrence at $s-i>0$ and the binary range. If the interval had no pair for $s$, then $B$ would vanish on every set site of $A$ in that interval. Starting with those sites, iteratively include the fourth vertex of every edge whose other three vertices are included. A finite check below shows that the result contains three entire successive rows of width $b$ in each interval. This gives $3b\ge L$ consecutive zeros of $B$ with nonnegative original sites, contradicting the gap property. Each interval therefore contributes a witness. Both first sites lie strictly below $s/2$, so the unordered pairs are distinct.

For $2b<s<112b$ the finite check uses fixed anchors $i=kb+c$ with $0\le k<64$, $|c|\le24$, and $0\le i<64b$. When $b<49$ the bound on $|c|$ is decreased to $(b-1)/2$, so that anchor coordinates are distinct. For every such $s$ except $2b+3$, at least two distinct unordered pairs have a set anchor and a set companion. At $s=2b+3$ the sites $3$ and $2b$ are both set. Their odd pair is distinct from the even pair $2b+(4b+6)=6b+6$.

## Extending the finite calculation to every width

Lay out a finite word in rows $i=jb+r$, $0\le r<b$. A displacement $hb+e$ changes the row by $h$ and the column by $e$, with the usual carry into an adjacent row. Every input of the recurrence and of one round of four-vertex propagation has $|e|\le3$. Indeed the row displacements of the four vertices are $0,0,1,2$ and their horizontal displacements are $0,3,0,3$; the difference between any two horizontal displacements is at most three.

Use period $p=192$ and cut $c_0=1344$. At a representative width $2304\le b<2496$, repeat the block of columns $[c_0,c_0+p)$ in each row an additional $m\ge0$ times. The new width is $b'=b+mp$. Let $\pi(r')$ be the original column of the new column $r'$. Before the cut it is $r'$, on the inserted copies it is $c_0+((r'-c_0)\bmod p)$, and on the remaining right portion it is $r'-mp$. This last portion starts with the original copy of the block.

The following local observation is used for both recurrences. Suppose successive neighborhoods of the cut agree in every original row:
$$
 X(j,c_0+t)=X(j,c_0+p+t)\qquad(-h\le t\le h).
$$
For any displacement $kb'+e$ with $|e|\le h$ in the expanded array, the value at that neighbor is the same as the value at the $kb+e$ neighbor of the folded site. Without crossing a copy boundary, the row and column translations commute directly. When a move crosses a copy boundary, the two possible columns differ by $p$ and are within $h$ of the corresponding block ends, exactly the comparison displayed above. A carry across a row end is unchanged because the insertion is internal and the distances of the outer columns from their respective row ends are preserved. The observation also preserves a requirement that all vertices of an edge belong to a fixed interval of complete rows. All uses below have $h\le24<p$ and the cut and block end lie more than $2h$ from ordinary row ends.

1. The first 66 rows of the representative companion word satisfy the displayed neighborhood equalities with $h=24$. The expanded rows obey the recurrence at every positive site. Input sites before zero are still zero, and the site at index zero remains the prescribed one. Uniqueness by forward induction identifies the expanded word with the actual companion word at width $b'$.
2. In each of $I,J$ perform parallel rounds of four-vertex propagation. In every representative row *before each round used* the equalities hold with $h=3$. Induction using the local observation identifies each propagated set at width $b'$ with the corresponding expanded set of cells from width $b$. Therefore the three consecutive full rows found by the checker remain full.
3. Write an expanded target as $s'=tb'+r'$ and fold to $s=tb+\pi(r')$. Copy the checked witness with anchor $kb+d$ to $kb'+d$. The anchor is near a row boundary and has the same value. Its partner has column displacement $-d$ from $r'$ in row $t-k$, with $|d|\le24$. The local observation preserves its value. Distinct anchors stay distinct. A collapse of two unordered pairs would require $s'=(k_1+k_2)b'+d_1+d_2$, placing $r'$ within 48 of a row boundary. At such columns folding preserves the distance to that boundary, and hence gives $s=(k_1+k_2)b+d_1+d_2$, contradicting distinctness of the original unordered pairs. The exception $2b+3$ folds from precisely $2b'+3$ and its odd and even witnesses persist.

The [finite checker](kuca_six_family.py) enumerates each allowed $13\le b<2496$. For the 64 representatives with $b\ge2304$ it performs all the neighborhood comparisons described above. At smaller widths it checks the required properties directly. It tests every target row $2\le t\le112$ and every column, a range containing the required bounded targets. To check anchored pairs in parallel, three distinct anchored hits already give two unordered pairs; two hits suffice where the target column is farther than $2\cdot24$ from a row boundary. For remaining columns the checker records the smaller member of each unordered pair and tests for two distinct values. All calculations use integer bit operations. The propagation uses the four neighbor bit planes from the previous round and restricts edge bases to leave the full edge inside the chosen interval.

Every allowed $b\ge2304$ differs by a nonnegative multiple of 192 from exactly one checked representative: admissibility is preserved since $6\mid192$. Thus the finite calculation proves the asserted coverage for every $b$, and the earliest additional even term cannot exist. $\square$
