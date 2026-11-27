# Four-row positive completion with two distinct triple columns

Mark Marosi and GPT · A human–AI collaboration

Let the two triple columns $A,B$ have supports $123$ and $124$, respectively. All other columns observe at most two entries. Observations are strictly positive and the width is finite. Rows 1 and 2 are shared; 3 and 4 are exclusive. Write $ij$ for a column observing exactly rows $i,j$, and call its pair **doubled** if at least two such columns occur.

**Theorem.** Every positive assignment has a signed real completion of rank at most two. Every assignment has an entrywise positive completion of rank at most two except on the following masks. Each listed mask admits positive observations having no nonnegative completion of rank at most two. Additional pair, singleton, or empty columns are allowed. Permute the two shared rows and the two exclusive rows independently.

| | Required pair columns in addition to the two triples |
| --- | --- |
| I | A pair $12$, and both $13$ and $23$ doubled. |
| II | A pair $12$, and all three pairs $13,14,34$ doubled. |
| III | A pair $12$, both $13,14$ doubled, and one of each of $23,24,34$. |

These are the three minimal obstructions up to the stated symmetries. With multiplicities truncated to $0,1,2$, exactly 122 of the 729 labeled masks are bad. Good masks give nonnegative rank at most two because ordinary and nonnegative rank coincide for nonnegative matrices of rank at most two. [Prior four-row results](four-row-completion.md) · [Kubjas and Metsälampi, Proposition 3.5](https://doi.org/10.1016/j.laa.2026.04.032)

## Signed feasibility and pair witnesses

If the observed restrictions of $A,B$ to rows 1 and 2 are independent, take these columns as a basis. The four row vectors are $(A_1,B_1),(A_2,B_2),(A_3,y),(x,B_4)$. Choose $x,y$ generically so that every two row vectors are independent. Indeed each pair determinant is a nonzero polynomial, including $A_3B_4-xy$. Every observed pair can now be interpolated independently. If the restrictions are proportional, scale $B$ so that they coincide, and complete both as the same positive full column. Add any second column whose coordinate ratios to that full column are all distinct. Its span with the full column fits every pair. Singleton and empty columns can always use a multiple of a positive column when the target completion is positive.

**I.** Restrict to rows 1,2,3. There is one full column and two of each of the three pair types, since $B$ contributes one occurrence of $12$. The earlier three-row obstruction assigns $(1,1,1)$ to $A$ and both $(1,3)$ and $(3,1)$ to each pair type. No nonnegative completion of rank at most two exists. Fill the extra observation of $B$ and any other observations positively. The signed argument above applies to all of them. [Three-row witness](positive-completion.md#two-witnesses)

**II.** Assign all observed entries of $A,B$ value one. Put unequal observations on pair $12$. In any rank-at-most-two completion rows 1 and 2 are then independent: they cannot be proportional because they coincide on $A$ and differ on the pair. Both triple columns agree on those rows, so they coincide everywhere and equal a full ones column. On each doubled pair $13,14,34$ observe both $(1,3)$ and $(3,1)$. Restriction to rows 1,3,4 again gives the three-row witness.

**III.** Use the following observations (a pair ratio is the value in the second listed row divided by the value in the first, which is set to one).

| Column | Values or ratios |
| --- | --- |
| $A,B$ | $A=(1,1,1,?)^T$, $B=(1,2,?,1)^T$ |
| $12$ | $1/4$ |
| $13,14$ | $1/10$ and $10$ on each pair |
| $23,24,34$ | $1/10,10,1/10$ respectively |

In any nonnegative rank-two completion the column on $12$ must equal $(7A-3B)/4$, because its values on rows 1 and 2 determine it. Thus $B_3\le7/3$ and $A_4\ge3/7$. Normalize rows by the positive entries of $A$. Every column is now an affine function of

$$
 t=(1,2,y,z),\qquad y=B_3,\quad z=1/A_4,\qquad 0\le y\le 7/3,
 \quad 0<z\le 7/3.
$$

Write $M=\max_i t_i$. Each column function is nonnegative on the entire interval between the smallest and largest coordinates. The high $13$ column has $f(1)=1$, $f(y)=10$. If $y\le1$, nonnegativity at 2 bounds $f(y)\le2-y\le2$, which is impossible. Therefore $y>1$. The slope $9/(y-1)$ and nonnegativity at $z$ force $z\ge1-(y-1)/9\ge23/27$. The high $14$ column has $f(1)=1$ and $f(z)=10z>2$. The same argument now gives $z>1$. The smallest coordinate is consequently 1.

The low $13$ column takes values $1,1/10$ at $1,y$. Nonnegativity at $M$ forces $y-1\ge(9/10)(M-1)$. The low $14$ column takes values $1,z/10$ at $1,z$; similarly $z-1\ge(1-z/10)(M-1)>(M-1)/2$. As $M\le7/3$, all three points $2,y,z$ lie in the right half of $[1,M]$. An affine function nonnegative on $[1,M]$ cannot grow by a factor greater than two between two points of that half in increasing coordinate order. For an increasing affine function this follows by comparison with $t-1$ and $(M-1)/(t-1)\le2$ there. Yet the three pair columns force ratios larger than two along the cycle $3\to2\to4\to3$: the normalized ratios are $10,10z,10/z$, respectively. Each arc would have to decrease the coordinate strictly. This contradiction rules out nonnegative completion. For all three witnesses the extra observations can be assigned any positive values because signed feasibility holds on every assignment.

## Positive constructions

**No pair $12$.** Use the two standard coordinate rows for rows 3 and 4. In the latent column space set $A=(A_3,M)^T$, $B=(M,B_4)^T$. For large $M$ the two observations $A_i,B_i$ in a shared row $i$ force its two coordinates to be

$$
 \left(\frac{M B_i-B_4 A_i}{M^2-A_3 B_4},\quad
       \frac{M A_i-A_3 B_i}{M^2-A_3 B_4}\right).
$$

Both are strictly positive and tend to zero. To fit a pair between $i$ and an exclusive row, set the appropriate coordinate of its column factor to the prescribed exclusive value. Its contribution to the shared row tends to zero. The remaining coordinate can therefore be chosen positive to reproduce the shared value. One large $M$ works for every pair. A pair $34$ determines its two positive coordinates directly. Both triples have positive factors and all row vectors are nonzero, so the completed matrix is positive.

For the remaining constructions place each row at a point $t_i$ in $[0,1]$ with a positive scale $a_i$. A column is evaluated as $a_if(t_i)$ for an affine function $f$. Partition the rows into a left and right class with exactly one shared row in each. Set $a_1=a_2=1$. As $\delta\downarrow0$, place each left point at $\delta^{h_i}$ and each right point at $1-\delta^{h_i}$, using distinct positive integer exponents within each class. Interpolate $A,B$ through their given values on rows 1 and 2 to obtain $f_A,f_B$. These affine functions converge uniformly to their positive endpoint interpolants. Define $a_3=A_3/f_A(t_3)$ and $a_4=B_4/f_B(t_4)$. These are positive for small $\delta$ and match the triples exactly. Write $l_i=\lim a_i>0$. If $i$ is exclusive and $r$ is its class's shared row, then $l_i=A_i/A_r$ for $i=3$, and $l_i=B_i/B_r$ for $i=4$.

Every crossing pair fits positively for all sufficiently small $\delta$, since the normalized values at its two points tend to positive values at opposite endpoints. For a pair within a class with observed values $q_i,q_j$, orient it toward the larger of $q_i/l_i,q_j/l_j$ if these differ. Choose exponents so distance from the class endpoint increases along each oriented pair, the ratio of tail distance to head distance tending to zero. The actual normalized values $q_i/a_i,q_j/a_j$ then have the same strict order and stay bounded above and below away from zero. In the distance coordinate the interpolant is increasing; its value at zero tends to the positive normalized tail limit, hence it is positive on $[0,1]$. These exponent choices exist for every acyclic orientation. If an edge connecting an exclusive row to its own shared row has equal limiting normalized values, the pair can be filled by a positive multiple of its original triple column exactly.

* **Two rows in each class.** If the within-class pair on each side occurs at most once, the preceding construction handles both. This applies when $13,24$ both have multiplicity at most one, or $14,23$ both do.
* **Both exclusive rows in the same class.** Call its shared row $r$. Suppose the two pair types $r3,r4$ each have multiplicity at most one. If $34$ is absent, the within-class graph is a forest and all normalized ties involve their own triple. If $34$ occurs once and at least one of $r3,r4$ is absent, the within-class graph is again a forest. The only further tie to check is an equal limiting normalized pair $34$.

For this tie, choose an exclusive row $j$ with no pair to $r$, and let $i$ be the other exclusive row. Reflect the class to the left end if necessary. Set $t_j=\delta$ and give $r,i$ the points $\delta^2,\delta^3$ in whichever order satisfies their pair (if present and strict). With $V=q_i/l_i=q_j/l_j$, take as a reference line $g(t)=V f_D(t)/D_r$, where $D$ is the original triple containing $j$. It fits the $j$ value $q_j/a_j$ exactly, and $g(t_r)=V$. With $E$ the original triple containing $i$, the normalized value $q_i/a_i=V f_E(t_i)/E_r$ differs from $g(t_i)$ by $O(\delta^2)$: both reference lines have bounded slopes and agree at $t_r$. The actual interpolant through $i,j$ therefore differs from $g$ uniformly on $[0,1]$ by $O(\delta)$ since $|t_i-t_j|$ is comparable to $\delta$. The reference line has a positive lower bound independent of small $\delta$. This proves positivity in the remaining tie case. Finiteness permits one $\delta$ for the whole assignment.

## Exhaustion

Assume a pair $12$ is present and the two-rows-per-class construction does not apply. At least one of $13,24$ and at least one of $14,23$ must be doubled. Choose one from each list; they meet at a vertex. If it is exclusive, obstruction I occurs. Otherwise one shared row has both exclusive pairs doubled. Let $r$ be the other shared row. We can assume $r3,r4$ each occur at most once, because a doubled one gives I. Two occurrences of $34$ give II. A single $34$ together with both $r3,r4$ gives III. Every remaining case satisfies the three-rows-in-one-class construction. This proves the asserted classification without an enumeration assumption. Removing any required observation column from one of I–III avoids all three patterns, proving minimality. Here deletion means selecting whole columns; the statement concerns the two-triple family.

## Prior work and scope

The 27 November 2026 search covered two incomplete basis columns, shared-row ratios, projective cross ratios, positive pair observations, and the authors' open and closed issues and pull requests. The authors' repository has computations for other ranks and examples. Kubjas and Metsälampi's general nested-polytope framework and Question 2 provide the motivating comparison; their small-mask theorem treats $3\times3$. Bernstein, Blekherman and Sinn study the four-triple missing-diagonal mask over the reals and complexes. The earlier four-row restriction supplies obstruction I. No earlier explicit two-distinct-triple classification was located. External priority remains unverified. [Kubjas and Metsälampi](https://doi.org/10.1016/j.laa.2026.04.032) · [Authors' repository](https://github.com/kaiekubjas/geometry-of-low-nonnegative-rank-matrix-completion) · [Bernstein, Blekherman and Sinn](https://arxiv.org/abs/1802.09513) · [Earlier four-row cases](four-row-completion.md)

## Independent review and replay

An independent internal reviewer challenged the tied $34$ pair in the three-rows-in-one-class construction. The original triples can have different slopes, so a limiting tie need not give an exact tie at finite $\delta$. Assigning the free row distance $\delta$ makes the interpolation denominator comparable to $\delta$ and the discrepancy at the other row $O(\delta^2)$. The resulting $O(\delta)$ perturbation of a uniformly positive affine function proves strict positivity. The reviewer also verified proportional shared-row data, the right-half contradiction and endpoint ties in III, the six labeled minimal masks, and the count of 607 constructive versus 122 obstructed cases. A separate exact nonlinear feasibility check confirmed the third obstruction.

The executable checks signed feasibility and nonnegative infeasibility on each displayed example using the vanishing of all $3\times3$ minors. It also checks an explicit positive rational completion in which the two normalized observations of $34$ tie only in the limit. The enumeration compares the construction and obstruction conditions on all 729 clipped masks. [Exact replay](../examples/four_row_two_triples.py)
