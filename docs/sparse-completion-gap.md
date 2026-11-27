# A constant error gap for sparse rank-two nonnegative matrix completion

Mark Marosi and GPT · A human–AI collaboration

It is NP-hard to distinguish the following two cases for a partially observed matrix with all observed values in $\{1,3\}$.

* There is an entrywise positive exact completion with nonnegative rank two.
* No product of two nonnegative factors of inner dimension two fits every observed entry within absolute error $1/100$.

Each column has at most three observed entries and each row at most nineteen. Every matrix in the reduction has an exact real rank-two completion. The factor inner dimension, the observation-degree bounds and the error tolerance are independent of the input size. The complexity claim is NP-hardness of this promise problem.

## Reduction

Take a loopless digraph $G$ of maximum total degree six. Deciding whether its vertices can be partitioned into two classes, each inducing an acyclic digraph, is NP-hard on this family. Opposite arcs are allowed. Isolated vertices may be deleted. The input may be assumed to contain an arc, since a disjoint directed edge can always be added. [Harutyunyan, Lampis and Melissinos, full version, Theorem 11](https://www.lamsade.dauphine.fr/~mlampis/papers/STACS21.pdf#page=18)

Make three rows $X_i,P_i,Q_i$ for each vertex $i$. A column $h_i$ has value one on those three rows. For each original arc $i\to j$, a separate column takes value one on $X_i$ and three on $X_j$.

We also make four columns for each edge of the undirected multigraph obtained by forgetting the directions while retaining one edge per original arc. Independently orient these edges for the following construction so that each vertex has indegree and outdegree at most three. To obtain such an orientation, add a temporary vertex adjacent to each odd-degree vertex, orient Euler circuits in every resulting component, then delete the temporary edges. For an edge assigned direction $i\to j$, give the four columns the observations in this table. A dash marks an unobserved entry.

| Row | $c_1$ | $c_2$ | $d_1$ | $d_2$ |
| --- | ---: | ---: | ---: | ---: |
| $P_i$ | 1 | 3 | 1 | 3 |
| $Q_i$ | 3 | 1 | 3 | 1 |
| $P_j$ | 1 | 3 | – | – |
| $Q_j$ | – | – | 3 | 1 |

Every column has at most three observations. Row $X_i$ has at most seven. A reference row $P_i$ or $Q_i$ occurs in its local column, four columns per outgoing edge of the auxiliary orientation and two per incoming edge. Its count is at most $1+4\cdot3+2\cdot3=19$. With $n$ vertices and $m$ arcs the complete construction has $3n$ rows and $n+5m$ columns.

## Exact completions

Parameterize every row by $(1-t,t)$. Put all $P_i$ at $t=0$ and all $Q_i$ at $t=1$. Represent a column defined by an affine function $f$ by its endpoint values $(f(0),f(1))^T$. Take the constant function one for every $h_i$. For $c_1,d_1$ use $1+2t$ and for $c_2,d_2$ use $3-2t$. For an exact real completion of any input, choose distinct rational $t$ in $(0,1)$ for the vertex rows and interpolate the two observations in each original arc column. The prescribed invertible minor on $P_i,Q_i$ ensures rank exactly two.

If the graph has two acyclic classes, the anchored-pair construction supplies parameters for the vertex rows so every arc interpolant is positive throughout $[0,1]$. Explicitly, let $s_i$ be one plus the longest length of a directed path from $i$ within its class. Use $t_i=5^{-s_i}$ in the first class and $t_i=1-5^{-s_i}$ in the second. At an arc from the first class, $t_i/t_j\le1/5$ for an internal arc and $t_i/t_j\le1/4$ for a crossing arc. Hence $f(0)=(t_j-3t_i)/(t_j-t_i)>0$, and $f$ is increasing. Reflection proves positivity for tails in the second class. Thus all completed entries are positive and the endpoint representation gives the nonnegative factorization. [Anchored-pair construction](anchored-pairs.md)

## Stability on one edge

Suppose a nonnegative factorization fits every observation within $\epsilon=1/100$. Write its row factors as row vectors and its column factors as column vectors, all with two nonnegative coordinates. We use row and column names also for these vectors. For an edge directed $i\to j$ in the auxiliary orientation, let $R_i$ have rows $P_i,Q_i$, and put

$$
C_0=\begin{pmatrix}1&3\\3&1\end{pmatrix},\qquad C=R_i[c_1\ c_2].
$$

The induced infinity norm is the maximum absolute row sum. Since $\|C-C_0\|_\infty\le2\epsilon$ and $\|C_0^{-1}\|_\infty=1/2$, the geometric series for the inverse gives $\|C^{-1}\|_\infty\le1/[2(1-\epsilon)]$. The same bound holds for $R_i[d_1\ d_2]$. In particular $R_i$ and both pairs of latent column vectors are invertible.

Write $R_j=S R_i$. To bound the first row $s$ of $S$, evaluate $P_j-P_i$ on $c_1,c_2$. The resulting row $r=(s-e_1^T)C$ has both entries of absolute value at most $2\epsilon$, because each entry compares two fits to the same observation. Consequently

$$
\|s-e_1^T\|_1=\|rC^{-1}\|_1\le\|r\|_1\|C^{-1}\|_\infty\le\frac{2\epsilon}{1-\epsilon}.
$$

Here $e_1,e_2$ are the standard coordinate columns and the row-vector inequality uses the maximum row sum of $C^{-1}$. Applying it to $Q_j-Q_i$ on $d_1,d_2$ bounds the second row relative to $e_2^T$. Thus $\|S-I\|_\infty<0.021$. As $R_j h_j$ differs entrywise from $\mathbf1$ by at most $\epsilon$,

$$
\|R_i h_j-\mathbf1\|_\infty
=\|S^{-1}(R_j h_j-S\mathbf1)\|_\infty
\le\frac{0.01+0.021}{1-0.021}<0.032.
$$

The same upper bound holds for $R_i h_i$, whose entries were observed within $0.01$ of one. For $h\in\{h_i,h_j\}$ put $v=C^{-1}R_i h$ and $v_0=(1/4,1/4)^T$. Since $C_0v_0=\mathbf1$ and $\|(C-C_0)v_0\|_\infty\le0.005$,

$$
\|v-v_0\|_\infty\le\frac{0.032+0.005}{2(1-0.01)}<0.01875.
$$

Invertibility of $R_i$ gives $h=v_1c_1+v_2c_2$ in the actual latent coordinates. These two basis vectors are nonnegative. For each coordinate $k$, both $h_{ik}$ and $h_{jk}$ therefore lie between $(0.25-0.01875)(c_{1k}+c_{2k})$ and $(0.25+0.01875)(c_{1k}+c_{2k})$. The sum is positive because the pair is invertible. The quotient of the upper endpoint by the lower is $43/37<7/6$. This gives $h_{ik}/h_{jk}\le7/6$ in either ordering of the edge.

## From an approximate fit to two acyclic classes

Color vertex $i$ by a coordinate $k\in\{1,2\}$ for which $X_{ik}h_{ik}\ge (X_i h_i)/2$, resolving a tie in favor of coordinate one. The fitted local observation gives $1-\epsilon\le X_i h_i\le1+\epsilon$, so the chosen $X_{ik}$ and $h_{ik}$ are positive. Within each class let $\ell$ be the other coordinate and assign the global real number $X_{i\ell}/X_{ik}$ to vertex $i$.

Consider an original arc $i\to j$ in class $k$, with column vector $a$. If the assigned number fails to increase, then $X_j\le(X_{jk}/X_{ik})X_i$ componentwise. Positivity of the observed tail ensures $X_i a>0$. Nonnegativity and the comparison of local columns on this adjacency give

$$
\frac{X_j a}{X_i a}
\le \frac{X_{jk}}{X_{ik}}
\le 2\frac{1+\epsilon}{1-\epsilon}\frac{h_{ik}}{h_{jk}}
\le 2\frac{101}{99}\frac76
< \frac{299}{101}.
$$

The fitted observations require the ratio to be at least $299/101$. Thus every monochromatic arc strictly increases its class's assigned number. Both classes are acyclic. This proves the promise gap. All comparisons of calibration data were local to one adjacency. The quantities strictly increasing around a putative cycle are ratios from a single global factorization.

## Prior work and scope

On 27 November 2026 we searched for fixed rank-two partial nonnegative factorizations, sparse positive observations, bounded-degree completion, three observations per column and additive maximum observed-entry error. The earlier anchored-pair construction uses a fully observed positive column. Kubjas and Metsälampi give geometric criteria for completion and classify masks for $3\times3$ matrices. Cao, Liang and Valiant study statistical recovery with two observations per row. Vandaele proves complexity results for Frobenius approximation of a fully observed matrix. Chawin and Haviv study matrix completion with positive semidefiniteness or bounded infinity norm. None of these results establishes this particular bounded-degree promise gap. The general mask classification remains open. [Anchored result](anchored-pairs.md) · [Kubjas and Metsälampi](https://doi.org/10.1016/j.laa.2026.04.032) · [Cao, Liang and Valiant](https://proceedings.mlr.press/v202/cao23d.html) · [Vandaele](https://arxiv.org/abs/2610.21874) · [Chawin and Haviv](https://doi.org/10.4230/LIPIcs.MFCS.2025.37)

The exact-threshold paper also compares positive completion with prescribed zeros and prescribed-rank correlation completion. [Related formulations](sparse-completion.md#scope-and-prior-work)

An independent internal adversarial reviewer tested the proof on 27 November 2026. The strongest objection was that a nearly singular choice of latent coordinates might make adjacent normalizations arbitrarily different and invalidate the ordering argument. The measured two-by-two system bounds each expansion coefficient between $37/160$ and $43/160$. Both basis columns are nonnegative, so the coordinatewise ratio bound survives any admissible latent factorization. The reviewer also checked zero coordinates, ties, the matrix norm estimates, degree counts, and the total-degree convention in Theorem 11. Independent publication priority and external peer review remain unverified.

The [exact check](../examples/sparse_completion.py) replays the numerical inequalities in the proof using rational arithmetic. The implication from an approximate factorization to a coloring and the NP-hardness conclusion are written proofs.
