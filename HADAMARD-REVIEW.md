# Review of the modular Hadamard results

## Public history rewrite, 27 November 2026

The history of the public repository Mapika/math was rewritten on 27 November
2026 to remove the Zelinsky and modulus-seven results from every commit. All
eight releases were deleted and republished from the rewritten commits. The
times below are UTC. Entries elsewhere in this register that give a release
time or a public commit hash describe the original publication. Those
original commits and release pages are no longer part of the public record,
so the original times cannot be checked on GitHub. A local backup of the
original history, the GitHub release metadata and the attachments is in
`../math-releases/backup-before-rewrite-2026-11-27`. The rewritten v0.8.0
tree passed the full check, including kernel replay of its 111 Lean modules;
the earlier rewritten tags were not re-verified. Main carries one further
commit, `ab40ad3adc04`, which notes the republication in the proof guide.
[Public releases](https://github.com/Mapika/math/releases)

| Release | Originally published | Original commit | Republished | Rewritten commit |
| --- | --- | --- | --- | --- |
| v0.1.0 | 12:34:57 | `645e661516d2` | 17:55:16 | `a4a8f72e21f6` |
| v0.2.0 | 15:05:31 | `5c852ecfa06e` | 17:55:17 | `3a73ce8f003e` |
| v0.3.0 | 15:25:44 | `8599031252b7` | 17:55:18 | `5019f3d8d1ce` |
| v0.4.0 | 15:44:00 | `9a794178c7d7` | 17:55:19 | `46101f4391b1` |
| v0.5.0 | 16:07:22 | `f2ce77b2702c` | 17:55:20 | `4d906a215f49` |
| v0.6.0 | 16:23:37 | `206b1d470f9a` | 17:55:21 | `cdc69818366b` |
| v0.7.0 | 16:40:06 | `6c3d67dacba2` | 17:55:22 | `ba8bbfe68baf` |
| v0.8.0 | 17:08:36 | `7865625fd5d1` | 17:55:24 | `1a33094efb9d` |

## Targets opened on the evening of 27 November 2026

**Prior-art check, 27 November 2026.** We read the theorem statements in
Kline's 21 November paper and checked his repository, which has one release
and no commits after 21 November. We searched for exact results at the moduli
below, for asymptotic results at every modulus, and for formalizations of
square-order T-matrices. The October survey lists the modular conjecture as
known only at moduli 5, 12 and 32 and their divisors. Kline adds 7, 11 and
13. Eliahou's published June paper covers two progressions at modulus 64 and
the survey reports an announcement for all orders. One of the two search
tools hit its rate limit, so the exact-modulus searches rest on a single
search engine and on GitHub.
[Kline](https://doi.org/10.5281/zenodo.24421216) ·
[Survey, §5.4](https://arxiv.org/html/2610.27175v2#S5.SS4) ·
[Eliahou](https://doi.org/10.1007/s10801-026-01544-5)

**Every modulus at large multiples of four, without an external hypothesis.**
Kline's Theorem G needs a power of two that depends on the modulus, and his
paper states that divisibility by four at every modulus is open. Our Lean
theorem `integer_matrices_of_xia` proves it from the hypothesis
`XiaDifferenceSets`. The exact subproblem is to prove that hypothesis in
Lean for every prime $q\equiv3\pmod 8$: four subsets of
$\mathbb F_q\times\mathbb F_q$ of size $q(q-1)/2$, with every point in an
even number of them and every nonzero difference occurring $q(q-2)$ times in
total. The source proof uses a partition of $\mathbb F_q$ into eight sets
derived from the octic classes of $\mathbb F_{q^2}$, quadratic Gauss sums,
and a calculus of half-lines through the origin. It cites one identity from
an earlier paper and leaves several cases as similar. The first milestone is
a complete written derivation and Lean proofs of the half-line lemmas and of
the reduction of Theorem 6 to the multiplication table of Theorem 3. The
formalized statement is a known theorem; what it would change is the status
of our all-moduli theorem. We found no formalization of this family.
[Xia, Xia, Seberry and Zuo, Theorems 1, 3 and 6](https://ajc.maths.uq.edu.au/pdf/32/ajc_v32_p061.pdf) ·
[Lean hypothesis](Unsolved/Papers/HadamardAllModuliInputs.lean)

*Result, 27 November 2026.* Lean proves `XiaDifferenceSets`
(`HadamardXiaDifferenceSets.xiaDifferenceSets`), and
`HadamardAllModuliUnconditional.lean` states the all-moduli theorems with the
hypothesis discharged: `integer_matrices`, `eventual_iff` and
`ordinary_progression`. All have axioms `propext`, `Classical.choice` and
`Quot.sound` only. The proof did not follow the planned milestone. A double
count along half-lines gives the difference count of a union of $q$
half-lines in terms of one character sum, and two orthogonality identities
for the octic class sums finish the count. The paper's Theorem 1, its
multiplication table (29) and the identity it cites from an earlier paper are
not used. The exact replay for primes up to 83 found misprints in the paper,
listed in the written proof; they do not affect its Theorem 6. The difference
sets are a published theorem and the Lean files for them are labelled KNOWN.
The statement labelled NEW is the modular theorem, which Kline's §1.3 names
as the open asymptotic $m$-modular conjecture for general $m$. The conjecture
of Eliahou and Kervaire for every order divisible by four stays open for
general modulus, and the threshold is not effective.
[Unconditional theorems](Unsolved/Papers/HadamardAllModuliUnconditional.lean) ·
[Proof of the hypothesis](Unsolved/Papers/HadamardXiaSets.lean) ·
[Written proof and errata](search/Wiki2/xia_difference_sets_blueprint.md) ·
[Exact replay](search/Wiki2/xia_difference_sets_check.py)

*Independent review of the unconditional theorem (internal, a separate agent
given the statement, sources and files without the discovery conversation).*
Verdict: could not falsify; label NEW. The reviewer unfolded
`integer_matrices` to a statement in Mathlib terms only, proved that
`HasMH 0` is the ordinary Hadamard property, checked boundary cases
(`HasMH 0 2`, `¬ HasMH 0 3`, `¬ HasMH 4 6`), replayed all 61 project modules
of the import closure with `leanchecker` (exit status zero), audited the
73,707 reachable constants for axioms and unsafe declarations, confirmed that
no tracked Lean file differs from the last commit, compared equation (36)
and Theorem 6 of the paper with the Lean sets, and ran its own exact check
at $q=3,11,19$ including perturbed constructions that fail. The strongest
objection: the label NEW is measured against an open problem whose only
written statement is one sentence in a six-day-old unrefereed deposit;
against the refereed conjecture for every order divisible by four the
theorem is an asymptotic partial result with a non-effective threshold, and
its ordinary-matrix core is a short assembly of published constructions.
Disposition: the label is kept, the docstring now names Kline's statement as
the source and says that the all-orders conjecture is not settled. Remaining
gaps: MathSciNet, zbMATH and Google Scholar were not searched; `leanchecker`
was not run with `--fresh`; the written proof in
`search/Wiki2/hadamard_all_moduli.md` and the errata were not reviewed line
by line; the review is internal and external review is still open. The
reviewer also noted four imported files without a STATUS line:
`HadamardMod128ProductSeed.lean`, `HadamardMod128Reduction.lean`,
`HadamardProductMaskOrbit.lean` and `HadamardProductMasks.lean`.

*Gaps closed, 29 November 2026.* STATUS lines: all four files now carry one
(two PARTIAL, two KNOWN). Fresh kernel replay: `lake env leanchecker
--fresh Unsolved.Papers.HadamardAllModuliUnconditional` (Lean v4.33.1,
replaying the whole environment including Mathlib) exited 0 after 23 minutes;
the three final theorems print only `propext`, `Classical.choice` and
`Quot.sound`. After a docstring-only credit edit the module was rebuilt and
replayed again with `leanchecker` (exit 0); final file SHA-256
51646aef537570b68f9740f3465598ae787a1b064883535ba1ce9df1f85ae7ef.
Priority: a separate agent searched the zbMATH Open API (keyword and citation
queries on Eliahou–Kervaire, Kuperberg, Lee–Szőllősi, Eliahou, de Launey,
Craigen), MR Lookup (full MathSciNet is paywalled), OpenAlex and Semantic
Scholar cited-by lists (substituting for Google Scholar, which refused
automated access with HTTP 429 and a cookie gate), arXiv (2610.27175 is still
at v2, nothing marked resolved), Zenodo (Kline's record has one version; his
13 later deposits are not modular), GitHub, formal-conjectures and
lefttosolve. No earlier statement or proof of the full theorem was found. Two
material partial overlaps, both dated 27 November 2026 and independent of
this work, are now credited in the written proof: the 4ndrxxs Lean
repositories ([formal-combinatorics](https://github.com/4ndrxxs/formal-combinatorics/tree/b5b7d5fe03ebaebdd9df5d3b033b410d863d54a8),
first push 05:19:21Z; [manuscript](https://github.com/4ndrxxs/kuperberg-modular-hadamard),
28 November), which prove all large multiples of four for odd moduli with at
most two prime factors and for $4p^aq^d$ and call the general odd case open;
and [Li](https://doi.org/10.5281/zenodo.24590879) (v1 14:01:24Z, files
restricted, abstract only), moduli 128 and 256. Our earliest public statement
of the full theorem is the initial commit of the public repository
`Mapika/math`, created 12:34:42Z on 27 November (then conditional on the Xia
sets). The ordinary-progression by-product is partly classical: Seberry's
1976 asymptotic theorem gives every class $z$ with $2^{v_2(D)}\mid z$; the
written proof now says so. Residual uncertainty: Li's full text, Eliahou's
2026 full text, full MathSciNet and Google Scholar citation lists, and
indexing lag of a few days.
Line-by-line review: a second internal reviewer, given the statement, sources,
written proofs, replays and Lean files without the discovery conversation or
earlier verdicts, re-derived every step of `hadamard_all_moduli.md` and of
Lemmas 1–12 of `xia_difference_sets_blueprint.md`, confirmed all five errata
by direct computation against the preprint, reran the three replays (all
pass) and grepped the 61-file closure for `sorry`, axioms and unsafe
constructs (none). Verdict PASS with corrections, all documentary: the
written proof now notes that the paper's printed proof of Theorem 6 is
defective (the statement is proved independently), that Lean replaces
Frankl–Rödl–Wilson by `HadamardFixedPattern.embeds` with threshold
$(s+1)4^{s+1}+s+1$, that the formal route treats $8\mid n$ separately by
`HadamardEightAsymptotic.all_large` without Xia input, and the Seberry scope
above; the blueprint now says its errata were read from the Wollongong
preprint. Strongest objection: the key input, Theorem 6 of Xia et al., has a
broken printed proof (misprinted table (29), incompatible normalisations in
Theorem 1). Disposition: resolved; the blueprint's proof avoids (29) and
Theorem 1, the errata were confirmed independently, and Lean proves the exact
hypothesis. Remaining gaps: whether the misprints also appear in the typeset
journal version; the review is internal and external review is still open.

**Modulus 17 at every multiple of four, in Lean.** Kline's Theorems A and B
are exact at 7, 11 and 13, and his Theorem C is asymptotic at every odd
prime. Our written proof and Python certificate claim every multiple of four
at 17, 19 and 23 from 163, 317 and 426 base orders. The exact subproblem is a
Lean theorem that a 17-modular Hadamard matrix exists at every positive
multiple of four, with every seed matrix certified in the kernel, followed by
19 and 23 if the method scales. We found no exact result at these moduli.
[Written proof](search/Wiki2/hadamard_small_prime_cover.md) ·
[Certificate](search/Wiki2/hadamard_small_prime_cover.py)

*Result, 27 November 2026.* Lean proves that a 17-modular Hadamard matrix
exists at every multiple of four (`HadamardModSeventeen.integer_matrix`), with
axioms `propext`, `Classical.choice` and `Quot.sound` only. Orders above 2584
reduce by the two projective steps and the skew-core step. A kernel-checked
table derives the 646 orders up to 2584 from 26 seed orders. Two seeds are
published ordinary Hadamard matrices from periodic Golay pairs of lengths 58
and 226. The other 24 were found by our own search, are orthogonal only
modulo 17, and are certified by `decide +kernel`. The proof takes no order
from the census of ordinary Hadamard matrices. The new content is the finite
range below Kline's Theorem C threshold at 17, which we did not compute.
Moduli 19 and 23 followed the same evening; see below.
[Lean theorem](Unsolved/Papers/HadamardModSeventeen.lean) ·
[Written argument and seed search](search/Wiki2/hadamard_mod_17_plan.md)

*Independent review of the modulus-17 result (internal, a separate agent
without the discovery conversation).* Verdict: holds, with corrections to
docstrings and credits that were applied. The strongest objection to the
theorem was that `lake build` had only replayed cached object files.
Disposition: the reviewer elaborated all twenty modules of the import closure
from source, restated the claim in a scratch file with no project
definitions, re-implemented the table check, and rebuilt all 24 seed matrices
from the Lean masks with separate code. We also replayed the four new modules
with `leanchecker`, which exited with status zero. The strongest objection to
the label was that the finite range might already be public. Disposition:
Kline's Theorem B is exact only at 11 and 13 and his Theorem C is asymptotic;
we read these statements in the paper source, and a further search on
27 November found no exact result at modulus 17. Remaining gaps: the Golay
masks were not compared with the cited sources, and the search for prior work
used one search engine.

*Result at modulus 19, 27 November 2026.* Lean proves that a 19-modular
Hadamard matrix exists at every multiple of four
(`HadamardModNineteen.integer_matrix`), standard axioms only. Orders above
3952 reduce by the skew-core step with skew order at most 72 and, at residue
one, by the regular square of the order-20 Paley matrix. A kernel-checked
table derives the 988 orders up to 3952 from 45 seeds: two published ordinary
matrices from periodic Golay pairs of lengths 202 and 226, and 43 matrices
found by our search that are orthogonal only modulo 19.
[Lean theorem](Unsolved/Papers/HadamardModNineteen.lean) ·
[Written argument and seed search](search/Wiki2/hadamard_mod_19_plan.md)

*Independent review at modulus 19 (internal, a separate agent given the
files and sources without the discovery conversation).* Verdict: could not
falsify; label NEW for the finite range is defensible. The reviewer restated
the claim with no project definitions, elaborated the five new modules and
then all 21 project modules of the import closure from source in a private
tree, ran `leanchecker` (exit status zero), confirmed that a falsified step
and a flipped seed bit are rejected, rebuilt all 45 seed matrices from the
Lean masks with separate code and checked every Gram entry, re-derived the
induction and the rule table, and compared the two Golay masks with
Đoković–Kotsireas §§3.5–3.6 bit for bit. The strongest objection is about
credit, and it applies to moduli 17 and 23 as well: the skew-core step that
drives most residue classes is, up to negating rows, the block matrix in
Kline's lemma "skew assembly" (cores on the diagonal, a skew conference
matrix off it), and the extension lemma he and Kuperberg use is due to Lee
and Szöllősi (Lemma 3.6). Kline also writes that "the same recipe may work
for other small primes" and that he has "not tried primes beyond 13". We
checked both passages in the paper source. Disposition: the label is kept,
because no exact statement at 17, 19 or 23 is public and the proofs are
self-contained; the credits were added to the written notes and, after the
modulus-23 review, to the Lean docstrings of the three proofs and of
`HadamardRealCoreExtension.lean`. Kline calls such block forms classical and
does not claim the assembly as new.
The reviewer estimated from Kline's proof that his threshold in class 2
modulo 19 is about 65 million, so the finite range is not empty; that
estimate is the reviewer's, not Kline's. Not checked: `leanchecker --fresh`,
the seed search itself, the good-matrix words against SageMath, MathSciNet,
zbMATH and Google Scholar.
[Kline, §2.1, Lemma "skew assembly" and closing remarks](https://doi.org/10.5281/zenodo.24421216) ·
[Lee and Szöllősi](https://arxiv.org/abs/1307.1981)

*Result at modulus 23, 27 November 2026.* Lean proves the same statement at
modulus 23 (`HadamardModTwentyThree.integer_matrix`), standard axioms only.
The bound is 4784 and the table derives 1196 orders from 83 seeds: three
published ordinary matrices from periodic Golay pairs of lengths 58, 202 and
226, and 80 matrices found by our search that are orthogonal only modulo 23.

*Independent review at modulus 23 (internal, a separate agent given the files
and sources without the discovery conversation).* Verdict: could not falsify;
label NEW for the finite range kept. The reviewer restated the theorem in
Mathlib terms only, elaborated the four new modules from source, ran
`leanchecker` on them (exit status zero), confirmed that a flipped seed bit
and a changed modulus are rejected, rebuilt all 80 new seed matrices from the
Lean masks with separate code and checked every Gram entry, including orders
4196 and 4748, re-derived the induction for every multiple of four up to
300000 and the rule table without circularity, and matched the length-58
Golay masks with the published enumeration bit for bit. The strongest
objection: the credits to Lee and Szöllősi and to Kline's skew assembly,
which this register said had been added to the Lean docstrings, were not yet
in the files when the review ran. Disposition: they were added afterwards to
the three main files, the modulus-23 steps file, `HadamardRealCoreExtension.lean`
and the three written notes. A weaker objection: the result follows with
modest effort from public data, and this repository's earlier census-based
certificate already claimed it; no exact statement at 23 exists outside this
project. Not checked: the fifteen older modules of the import closure from
source, `leanchecker --fresh`, the seed search itself, the length-202 and
length-226 masks against their source at this modulus (the modulus-19 review
compared them), MathSciNet, zbMATH and Google Scholar.
[Lean theorem](Unsolved/Papers/HadamardModTwentyThree.lean) ·
[Written argument and seed search](search/Wiki2/hadamard_mod_23_plan.md)

*Note on the earlier certificate.* The reviewer of the Lean proof questioned
whether the Python certificate may treat order 668 as an ordinary Hadamard
order. It may: the October survey reports ordinary matrices at 668 and the
eleven other orders that were open below 2000, announced on 12 August 2026,
and lists 2396 as the smallest open order. The certificate for 19 and 23
still rests on that census.
[Survey, §3 and Table 5](https://arxiv.org/html/2610.27175v2)
