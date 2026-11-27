# Four-row positive rank-two completion: a complete mask classification

Mark Marosi and GPT · A human–AI collaboration

Let a mask specify the observed rows of each column of a real matrix with
four rows and any finite number of columns. Call the mask *good* if every
strictly positive assignment that has a real completion of rank at most two
also has an entrywise nonnegative completion of rank at most two. For
nonnegative matrices of ordinary rank at most two, this also gives a
factorization of inner dimension two with nonnegative factors.
[Proposition 3.5, p. 91](https://aaltodoc.aalto.fi/server/api/core/bitstreams/29ad6e22-50ce-4e4d-8fb6-c021712a3416/content#page=11) · [Published §6, Question 2, p. 112](https://aaltodoc.aalto.fi/server/api/core/bitstreams/29ad6e22-50ce-4e4d-8fb6-c021712a3416/content#page=32)

**Theorem.** The table below decides goodness for every four-row mask. On
each good mask, every eligible assignment even admits an entrywise strictly
positive completion. On each bad mask, strictly positive observations can
force a negative entry in every signed rank-at-most-two completion. Exactly
17 inclusion-minimal bad types occur up to relabeling the rows. Every bad
mask has a bad submask on at most **ten whole columns**, and ten is sharp.

A *pair*, *triple* or *full column* observes exactly two, three or four
rows. Ignore singleton and empty columns. A pair is *doubled* when its
support occurs at least twice. Two triples have different types if they
observe different row sets. All rules allow permuting the row labels.
The following are precisely the bad cases; every other case is good.

| Full columns | Triple columns | Additional condition for failure |
| --- | --- | --- |
| At least two | Any | At least one pair or triple occurs. |
| One | None | The doubled pairs include a triangle, or a row has three doubled spokes and each pair of its three neighbors occurs. |
| One | One, on $T$ | Some pair is contained in $T$. |
| One | At least two, all on $T$ | At least one pair occurs. |
| One | At least two different types | Always. |
| None | None | Never. |
| None | One, on $T$ | All three pairs contained in $T$ are doubled. |
| None | At least two, all on $T$ | Some pair is contained in $T$. |
| None | At least two different types, one repeated | Always. |
| None | Two different types, one copy of each | One of patterns I–III below occurs. |
| None | Three different types, one copy of each | No leaf belongs to every pair. The leaves are the three rows outside the common intersection of the triples. |
| None | All four different types | Always. |

For the two-distinct-triple row take the supports to be $123$ and $124$,
interchange rows 1 and 2 or rows 3 and 4 as needed, and require a
pair $12$ in each of the following patterns.

| Pattern | Other required pairs |
| --- | --- |
| I | $13$ and $23$ are doubled. |
| II | $13$, $14$, and $34$ are doubled. |
| III | $13$ and $14$ are doubled, and $23$, $24$, and $34$ each occur. |

Two different triples alone always allow a positive completion. For three
different triples the empty collection of pairs has every leaf in common
and is likewise good. The constructive proofs cover equal observations
and proportional rows. [Two different triple supports](four-row-two-triples.md) ·
[Three different triple supports](four-row-three-triples.md)

## Two columns per support suffice

For any number of rows, truncating the multiplicity of **each** support to two preserves goodness. This statement also holds if the target completion is required to be strictly positive.

To see this, take any assignment on the original mask with a signed rank-at-most-two completion. For a nonempty support $S$, all observation vectors of that type lie in the projection onto $S$ of one at-most-two-dimensional column space. Divide each vector by its positive coordinate sum. The normalized vectors now lie in an affine subspace of dimension at most one. The two extreme points of this finite set are among the observations. Every original vector is a nonnegative linear combination of their unnormalized representatives, with at least one coefficient positive. When there is only one extreme point, any second column of that support can also be retained to meet the truncated multiplicity. Empty columns have no constraints. A nonnegative completion fitting the retained columns extends to all columns by taking the same combinations of the completed representatives. These combinations also preserve strict positivity. Conversely any obstructing assignment on the truncated mask extends to the full multiplicities by making identical copies of columns of the same support. This argument does not require an everywhere-positive vector in the signed column space.

Singleton and empty columns may be discarded. For a nonnegative completion of the remaining columns, a singleton on an observed row can be obtained by scaling any completed column positive in that row. If a row has no retained observations, copy an observed row first. When there are no retained columns, a positive rank-one filling suffices. The signed extension works by the same scaling and copying. Thus for four rows the general question reduces to at most $2(6+4+1)=22$ substantive columns, or at most twenty in the absence of a full column. A counterexample on a four-row mask has a witness submatrix within these bounds.

## Proof for masks containing a full column

Normalize one full column to all ones by positive row scaling. In an ordinary completion of rank at most two, each other column is then an affine function of one parameter $t_i$ per row. A rank-one completion permits all functions to be constant. An anchored failure below extends to any extra supports by taking their data from the full ones column of its signed witness. Pairs and triples below mean columns with support of size exactly two and three.

The pair-only case follows from the anchored-pair theorem. [Four-row anchored-pair classification](anchored-pairs.md#four-rows)

**At least two full columns.** If all other supports have size at most one or four, the full positive columns themselves span dimension at most two whenever a signed completion exists. They suffice to fill every singleton positively. For a partial column on $S$ with $2\le |S|<4$, set the first two full columns to $1$ and $1+t$. Choose $t$ nonnegative and distinct on $S$ with $t\le2$ there, and set $t=3$ at a missing row. Observe $5-2t$ on $S$. It is positive there, and the two distinct observations determine the value $-1$ at the missing row. Evaluating the same three functions gives a signed witness.

**An internal pair.** In the presence of a triple $T$, choose $t=0,1$ on the pair and $t=2$ on the remaining row of $T$. The triple observes $1+t$, and the pair observes $3-2t$. The two affine coordinates on the pair are independent, so the value $-1$ is forced on the third row in every rank-two completion. Any value of $t$ on the fourth row gives a signed witness.

**Two different triple supports.** Label them $123$ and $124$. Choose $t=(0,1,2,3)$, observe $5-2t$ on $123$ and $1+t$ on $124$. On rows 1 and 2 the latter column and the full ones column are independent. The first triple must therefore equal $7\mathbf1-2(1+t)$ on every row, forcing $-1$ at row 4. The given functions furnish a signed completion.

**Two identical triple supports and an external pair.** Assign coordinates $0,1,2$ to the three rows of $T$, with $t=1$ on the row of the external pair. Observe $1+t$ and $3-t$ on the two triples. The first triple and the full ones column define the affine coordinate globally. The second triple equals $3-t$ at the fourth row as well, so nonnegativity of these two columns forces $-1\le t_4\le3$. In the pair column prescribe $f(1)=1$ and $f(t_4)=4$. Nonnegativity of $f$ at 0 and 2 forces its slope to have absolute value at most one, hence $f(t_4)\le3$. A signed completion exists by choosing $t_4=2$ and $f(t)=1+3(t-1)$.

**Good cases with triples.** If all triples have the same support and there are no pairs, take any signed completion of rank at most two and copy one of the three observed rows to the fourth. All its substantive entries are now positive and the normalized full column stays all ones. If there is just one triple and every pair touches the outside row, use the three positive normalized triple values as $t_i$ on $T$ and set $t_4=M$ larger than all of them. The triple is the function $t$. For a pair with values $a,b>0$ on $i,4$, take the affine interpolant through $(t_i,a),(M,b)$. At every fixed $t_j$ on $T$ its value tends to $a>0$ as $M\to\infty$. One finite $M$ works for all pairs. This construction also covers ties and a constant observed triple.

## Removing a row that occurs only in pair and singleton columns

Suppose a new row appears only in columns that observe at most one old row. Any strictly positive rank-at-most-two completion of the old columns with at least two observations extends to a strictly positive completion fitting **arbitrary** positive pairs incident with the new row. Empty and singleton columns are free as above.

In rank one, write the old positive columns as positive multiples of a positive vector $p$. Give each old row $i$ the factor $(p_i,0)$, give the new row $(0,1)$, and use positive values for the second coordinate of each old column factor. Every new pair can be fitted independently with both factor coordinates positive. When no old columns exist one may use $p=\mathbf1$.

In rank two, denote the strictly positive completed old columns by $c_j$ and their span by $L$. The part of $L$ in the strictly positive orthant, normalized to coordinate sum one, is an open interval in an affine line. The normalized $c_j$ form a finite subset. Choose a point $w_0$ in this interval strictly to one side of all of them. There is a linear functional $\ell$ on $L$ vanishing at $w_0$ and strictly positive on all $c_j$. Choose positive $e\in L$ with $\ell(e)=1$ by scaling an old column. Add the new row as the functional $M\ell$ for $M>0$. Each old completed column extends positively. For a pair observing $a>0$ in old row $i$ and $b>0$ in the new row use the vector

$$
  \frac{a-be_i/M}{(w_0)_i}\,w_0+\frac{b}{M} e\quad\text{in }L.
$$

One large $M$ makes every coefficient positive, and this vector fits both observations. All columns lie in the two-dimensional graph of $M\ell$ over $L$.

Consequently, if there is no full column and all triples have the same support $T$, the four-row mask is good precisely when the three-row mask on $T$ consisting of these triples and the pairs internal to $T$ is good. The three-row theorem supplies strictly positive completions in all its good cases. For a bad case use its explicit signed witness containing an everywhere-positive full column on $T$. Extend the outside row to be a copy of one old row, and observe a copy of the positive witness column on every new pair. This preserves the signed witness and the obstruction restricts to $T$. In particular:

* With no triple every mask is good.
* With exactly one triple, every internal pair type must occur at least twice for failure.
* With at least two triples on $T$, failure occurs precisely when there is a pair internal to $T$.

If two triples have support $T$ and a third has a different support $U$, the mask is always bad. On $T$, the third triple observes only the pair $T\cap U$. Use the three-row witness with two positive full columns and a pair forcing a negative third entry. Lift the signed witness to four rows by copying either row of $T\cap U$ into the outside row. The observation of the third triple on the outside row is then positive. All other columns can take data from the first positive full witness column, extended by the same copied row. [Three-row theorem and witnesses](positive-completion.md)

## Four triples with different supports

The positive partial matrix with all four diagonal entries missing can already distinguish signed from nonnegative rank-two completion. Take

$$
 \begin{pmatrix}
 ?&1&1&3\\
 1&?&1&2\\
 1&2&?&1\\
 1&3&1&?
 \end{pmatrix}.
$$

An exact signed rank-two completion has diagonal $(1,3/2,1,-1)$. Its columns are $1,1+t/2,1,3-t$ as affine functions of $t=(0,1,2,4)^T$. To exclude every nonnegative completion, distinguish two cases in a completion of rank at most two.

* If rows 2 and 4 are independent, columns 1 and 3 agree on a basis of the row space. They are equal and hence are both the full ones column. Columns 1 and 4 are independent on rows 1 and 3. There the second column equals $5/2$ times column 1 minus $1/2$ times column 4. This identity holds everywhere and forces the last diagonal entry to be $-1$.
* If rows 2 and 4 are dependent, their entries in column 1 force the rows to be identical. On columns 2 and 4, rows 2 and 3 restrict to $(3,2)$ and $(2,1)$, which are independent. The restriction of row 1 is $(1,3)$, so row 1 equals five times row 2 minus seven times row 3 on every column. This forces the first diagonal entry to be $-2$.

Any mask containing one column of each triple support is therefore bad. Assign all extra columns from the positive ones vector in the displayed signed witness. On just the four triples, deleting any row gives a three-row mask with one full column and one of each pair type, which is good. Deleting any column gives its transpose up to relabeling and is also good. Thus the failure genuinely requires four rows and four columns.

Bernstein, Blekherman and Sinn studied precisely this missing-diagonal mask. Their Example 3.1 gives the algebraic conditions for complex completion, considers real typical ranks, and exhibits data for which real rank two is impossible. The distinction here is between two sorts of real completion of strictly positive data, with a signed rank-two witness explicit. Kubjas and Metsälampi's Remark 3.8 discusses three rows and credits Blekherman for an argument about $n-1$ missing diagonal entries. [Bernstein, Blekherman and Sinn, Example 3.1](https://arxiv.org/pdf/1802.09513#page=9) · [Kubjas and Metsälampi, Remark 3.8](https://aaltodoc.aalto.fi/server/api/core/bitstreams/29ad6e22-50ce-4e4d-8fb6-c021712a3416/content#page=11)

## Proof for two and three distinct triple supports

With two distinct triple supports and no repeated triple, the common rows
can be labeled 1 and 2. The three obstructed cases have explicit positive
data with signed witnesses. For the converse, the pair observations either
admit a direct construction with independent rows or admit an affine
interpolation that places the relevant row parameters near two endpoints.
The companion proof treats the limiting tie on the pair joining the two
exclusive rows. For a fixed pair of supports, 122 of 729 clipped pair
patterns are bad. [Full two-triple proof](four-row-two-triples.md)

With three distinct triple supports their intersection consists of one row.
If all pairs contain a common leaf, use that leaf to normalize the columns.
Choosing a large positive value in its sole missing triple position gives
a positive affine interpolation of all observations. Otherwise the pair
supports contain two distinct spokes from the common row, a spoke and a
disjoint pair, or a triangle on the leaves. Each has an explicit
signed-completable obstruction with values in $\{1,2,3\}$. For a fixed
common row, 73 of 729 clipped pair patterns are good.
[Full three-triple proof](four-row-three-triples.md)

## Why ten columns are necessary and sufficient

Read the obstructed cases as whole-column patterns. With one full column
and pairs only, the doubled triangle uses seven columns including the
anchor. Three doubled spokes plus the triangle on their neighbors use
ten. All anchored obstructions containing a triple use at most four
columns. Without a full column, a single triple support needs at most
seven, two distinct triples with one support repeated need only three,
and four distinct triples need only four. Patterns I, II and III use
seven, nine and ten columns respectively. Three distinct triples with
one copy of each need at most six. This proves the upper bound directly
from the classification.

For sharpness take the ten-column mask consisting of one full column,
three doubled spokes from one row, and a single pair on each of the three
leaf edges. Removing the anchor leaves only pair columns, a good mask.
Removing a spoke column destroys the only doubled three-spoke star, and
removing a leaf edge destroys its required neighbor triangle. There is
no doubled triangle, since none of the leaf edges is doubled. Every
proper whole-column subset of this mask therefore avoids both anchored
obstructions or loses its anchor. The minimum possible universal
whole-column witness bound is ten.

## Finite catalogue and use of the classifier

Six pair supports, four triple supports, and one full support remain
after discarding columns of size at most one. Truncating each of these
eleven multiplicities to $0,1,2$ gives $3^{11}=177{,}147$ labeled
multiplicity vectors. Exactly **8,324 are good** and **168,823 are bad**.
The classifier scans all these vectors, identifies the vectors minimal
under deleting whole columns, and groups them under the 24 row
permutations. There are **141 labeled minimal bad vectors**, in the
following 17 types.

| Width of a minimal bad mask | 3 | 4 | 5 | 6 | 7 | 9 | 10 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Types up to row and column permutations | 6 | 2 | 2 | 1 | 3 | 1 | 2 |

The classifier takes one integer per column, with bit $i$ selecting
zero-indexed row $i$. For example, supports $7,11,13,14$ observe three
different rows per column and form the bad four-by-four missing-diagonal
pattern. From the repository root run
`python3 examples/four_row_classifier.py 7 11 13 14` to classify this
mask, or `python3 examples/four_row_classifier.py` to reproduce the counts.
Its output describes the universal property of a mask; individual
positive data on a bad mask may still have a positive fit.
[Classifier and catalogue](../examples/four_row_classifier.py)

The following gives one representative of each minimal type in the
same bit encoding. Within each bracket the integers are the supports
of separate columns. Permuting rows or reordering columns gives the
same type.

| Width | Minimal column-support multisets |
| --- | --- |
| 3 | `[3,7,7]`, `[3,7,15]`, `[3,15,15]`, `[7,7,11]`, `[7,11,15]`, `[7,15,15]` |
| 4 | `[3,13,13,15]`, `[7,11,13,14]` |
| 5 | `[3,5,7,11,13]`, `[3,7,11,12,13]` |
| 6 | `[3,5,6,11,13,14]` |
| 7 | `[3,3,5,5,6,6,7]`, `[3,3,5,5,6,6,15]`, `[3,3,5,5,6,7,14]` |
| 9 | `[3,3,5,5,6,6,9,11,13]` |
| 10 | `[3,3,5,5,6,9,9,10,12,15]`, `[3,3,5,5,6,9,10,11,12,13]` |

## Sources and verification

Kubjas and Metsälampi ask which masks permit replacing a real rank-two
completion by a nonnegative one, including the strictly positive
observation case. Their three-by-three theorem also allows observed
zeros. The classification here covers four rows, positive observations
and arbitrary finite width. Bernstein, Blekherman and Sinn analyze the
four-by-four missing-diagonal mask over the real and complex numbers.
The search on 27 November 2026 checked the source paper, recent preprints,
the authors' example repository and public proof submissions for matching
four-row results. Historical priority remains unverified.
[Published Question 2](https://aaltodoc.aalto.fi/server/api/core/bitstreams/29ad6e22-50ce-4e4d-8fb6-c021712a3416/content#page=32) ·
[Bernstein, Blekherman and Sinn](https://arxiv.org/abs/1802.09513) ·
[Authors' example repository](https://github.com/kaiekubjas/geometry-of-low-nonnegative-rank-matrix-completion)

Independent internal reviews covered both branches of the missing-diagonal
obstruction, proportional shared rows and tied pair data in the two-triple
construction, and missing center entries that may equal zero in the
three-triple obstruction. The last proof uses homogeneous column
coordinates to include those zero-center cases. Exact real-feasibility
checks verify signed existence and nonnegative infeasibility for the
displayed examples. A separate reviewer encoded the 17 minimal support
multisets directly from the component proofs, generated their 24 row permutations and
used an independent base-three upward-closure calculation. It agreed
with the case classifier on all 177,147 vectors and verified the
single-column deletions of all 141 labeled minimal failures. Here
containment allows adding whole columns of any support. Specifying
extra entries inside existing columns changes the mask in a different
way. These checks supplement the written
classification proofs. External peer review remains open.
[Four-row checks](../examples/four_row_check.py) ·
[Two-triple checks](../examples/four_row_two_triples.py) ·
[Three-triple checks](../examples/four_row_three_triples.py)
