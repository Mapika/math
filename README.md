# Mathematical research by Mapika

Mathematical research by Mark Marosi and GPT, a human–AI collaboration. The collection includes written proofs, Lean certificates and executable checks.

## Open-problem proofs

The research collection includes Boyd’s Shallit nonrecurrence question and two floor-sequence proposals, the Chen–Lin direction-flip threshold for tournament paths, an infinite family at binary weight fifteen, and Ehrhart positivity for generalized snake posets. Each entry links the original question, the proof and its checks. [Research index](research/README.md)

## Matrix completion

**Can a few integer observations force an irrational answer?** Yes. There are matrices whose observed entries are all 1s and 2s and whose unique real rank-two completion is strictly positive. One missing corner has arbitrarily large algebraic degree. Ferudun previously derived the generic bordered-cycle equation. The proof gives an explicit binary family with a unique real solution. [Construction and proof](docs/binary-completion-degree.md) · [Ferudun’s paper](https://eulersolve.org/papers/owr-13346-003/)

**What if one column is almost complete?** If one column has at least one positive observation and at most a fixed number of missing entries, deciding whether nonnegative rational observations admit a nonnegative real completion of rank at most two is NP-complete. The other columns can have arbitrary observation patterns. When the distinguished column is complete, every feasible instance has a polynomial-size rational witness. [Proof and encoding](docs/almost-complete-column.md) · [Exact checks](examples/almost_complete_column.py)

**How hard is it to recognize a pattern that works for every data set?** Suppose one column is fully observed and every other column observes a pair of rows. Recognizing patterns where every positive assignment admits a nonnegative rank-two fit is complete for the second level $\Pi_2^{\mathrm P}$ of the polynomial hierarchy. This also holds with no repeated pair. Equivalently, it is that hard to recognize simple graphs for which every orientation admits a partition into two acyclic vertex sets, even at maximum degree twelve. [Theorem and proof](docs/universal-anchored-masks.md) · [Exact checks](examples/universal_anchored_masks.py)

**When is sparse rank-two completion tractable?** For positive rational data, an exact algorithm reduces the work to a graph whose size is linear in the number of independent cycles. If no two vertices of degree at least three are adjacent after pruning leaves, every positive assignment admits a strictly positive rank-two fit. [Path reductions and running time](docs/sparse-paths.md) · [Exact solver](examples/sparse_paths.py)

**When can four rows of positive observations be filled without negative entries?** For four rows and any number of columns, 17 minimal observation patterns characterize failure. If no selection of whole columns has one of those patterns, every positive data set that fits a real matrix of rank at most two also fits a nonnegative one of rank at most two. If a pattern permits failure, at most ten whole columns suffice to demonstrate it. Ten is sharp. The proof treats all column counts, and the accompanying program classifies any supplied pattern. [Four-row theorem](docs/four-row-completion.md) · [Classifier](examples/four_row_classifier.py) · [Original question](https://doi.org/10.1016/j.laa.2026.04.032)

**How many observations per column make a nonnegative rank-two fit hard?** If all observations are positive and each column has at most two, a positive completion of rank at most two always exists. Allowing three makes exact feasibility NP-hard, even with only the values 1 and 3, at most five observations per row, and a guaranteed signed rank-two fit. With the values 1, 2 and 3, four observations per row already suffice for hardness. These instances force some missing entries to zero. A two-value reduction at the same degree bounds uses 1 and the golden ratio. A separate reduction with at most nineteen observations per row gives a uniform error gap. It is NP-hard to distinguish an exact positive fit from data for which every pair of nonnegative factors of inner dimension two misses some observed entry by more than 0.01. The reductions have written proofs. The Python example checks small witnesses and the arithmetic behind the gap using exact fractions. [Two-versus-three threshold](docs/sparse-completion.md) · [Four-per-row proof](docs/four-observations-per-row.md) · [Golden-ratio proof](docs/two-observation-values.md) · [Error-gap proof](docs/sparse-completion-gap.md) · [Exact checks](examples/sparse_completion.py)

**How hard is an exact fit with two nonnegative factors?** Suppose one column is completely observed and every other column gives just two values. Deciding whether two nonnegative factors fit the data is NP-complete, even when the observations are all 1 or 3 and a signed two-factor fit always exists. The proof encodes a graph-coloring problem and gives an explicit criterion for four rows. Lean checks the two inequalities used in the reduction. [Hardness proof and graph criterion](docs/anchored-pairs.md) · [Lean inequalities](Unsolved/Papers/AnchoredPairSeparation.lean) · [Four-row enumeration](examples/anchored_pairs.py)

**Which missing values allow two nonnegative factors?** For a matrix with three rows and any finite number of columns, two configurations characterize when positive observations can force a negative entry in every real completion of rank at most two. On a three-by-four matrix, 3,886 of the 4,096 observation patterns always allow a nonnegative completion whenever a real one exists. The written proof covers every width. Lean certifies the seven-column counterexample. [Classification and proof](docs/positive-completion.md) · [Lean certificate](Unsolved/Papers/PositiveCompletionObstruction.lean) · [Exact enumeration](examples/positive_completion.py)

## Deep linear networks

**Can we predict which initial matrices give equal singular speeds?** At depth two there is an exact test. Split the rows of $I+Q$ and $I-Q$ into two bases, where $Q$ is the initial orthogonal polar factor. Whenever a split exists, the initial polar factor also determines the limiting direction. In certain width-four examples the observed diagonal fits to $o(1/t)$, yet the singular speeds converge more slowly than every inverse power of training time. [Theorem and example](docs/thermal-polar-faces.md) · [Exact certificates](examples/thermal_polar_certificates.py) · [Endpoint computation](examples/thermal_polar_endpoints.py)

**What does the rank of a deeper network tell us?** At depth greater than two, suppose every coordinate occurs in a nonzero row or column of the limiting direction of an escaping network. Then every observed diagonal entry converges to its target and the limiting direction loses at most one rank. This applies to every escaping circulant network. Odd-width examples attain the bound even though all their unscaled singular values grow. [Depth and rank theorem](docs/thermal-deep-profiles.md) · [Training replay](examples/thermal_deep_profiles.py)

**What does a typical depth-two network learn if training runs forever?** For the balanced linear model trained on diagonal ones at fixed positive temperature, almost every invertible start of width $d\ge3$ fits the diagonal. Every singular value grows at the same speed $(d-1)/(2\beta)$, where $\beta$ is inverse temperature. The initial orthogonal polar factor determines the limiting direction through a convex minimization. At width three with a Gaussian start, the sixteen possible signed three-cycles have equal probability. [Proof and direction formula](docs/thermal-generic-spectrum.md) · [Training replay](examples/thermal_generic_spectrum.py)

**Can you tell from the starting matrix whether training escapes?** For the balanced square linear network trained on diagonal ones at fixed positive temperature, the answer is yes at every depth and width of at least two. Training stays bounded exactly when independently changing row signs can make the initial product symmetric positive definite. Every other invertible product grows without bound. At depth two we identify all finite limits, including the exact temperature where one singular value vanishes. The proof credits Treviño’s higher-depth equilibrium and stable-dimension theorems. [Basin classification](docs/thermal-bounded-basins.md) · [Numerical replay](examples/thermal_bounded_basins.py)

**Can a network grow forever while its training error stays positive?** At every width of at least three there are explicit full-rank starts where this happens. In one family a single singular value vanishes while all the others diverge. The proofs give the rates of growth and decay. A small rotation of one such starting matrix makes the perturbed trajectory travel arbitrarily far from the original one. Generic limiting loss at greater depths remains open. [Positive limiting loss](docs/thermal-wide-blocks.md) · [Singular escape at every width above two](docs/thermal-singular-escape.md) · [Perturbation theorem](docs/thermal-transverse.md)

**What happens if training continues at a fixed positive temperature?** In the balanced two-by-two model trained on two diagonal ones, almost every invertible start eventually escapes to infinity while the training loss falls to zero. At depth two, both singular values grow linearly. At every greater depth, whichever unobserved entry started larger in absolute value eventually dominates the matrix and keeps its initial sign. The proofs give the growth rates and classify every invertible start at depth two. For wider networks we also give a limiting-direction corollary of prior results on gradient flows. [Depth two](docs/thermal-fixed-two.md) · [Greater depths](docs/thermal-fixed-deep.md) · [All-width corollary and sources](docs/thermal-global-escape.md)

**What does depth change in the entries a network never sees?** Train a balanced two-by-two linear network to fit two diagonal ones, starting from a small end-to-end matrix with independent standard Gaussian entries before scaling. At depth two, half of the limiting completions have rank one. At every greater depth they all have rank one with probability one. These are limits as the initialization shrinks after training. A separate theorem gives the training basin at any fixed scale, including exceptional starting matrices that miss one or both targets. Treviño predicted the Gaussian laws and proved structured cases. Shin and Yun derived the depth-two row dynamics and proved a greater-depth result for structured initializations. [Shin and Yun](https://arxiv.org/abs/2603.04703) · [Treviño, §§11–12](https://arxiv.org/html/2610.05551v1#S11) [Original problem](https://github.com/Math-for-AI-Safety/MAIS/issues/32) · [Depth two](docs/depth-two-gaussian.md) · [Greater depths](docs/deep-small-initialization.md) · [Basins](docs/training-basins.md)

**How does the smaller singular value behave on average?** At depths three and four, for almost every fixed positive-determinant Gaussian draw, the smaller trained singular value is asymptotic to a finite coefficient times the initialization scale. The average over those draws divided by the scale tends to infinity. The proof gives the tail constant and the exact moment threshold at every depth greater than two. [Gaussian singular-value law and proof](docs/gaussian-error-tails.md) · [Distribution replay](examples/gaussian_error_tails.py)

**How long does a weak entropy term keep the network near its original fit?** At every depth of at least two and along almost every Gaussian initialization direction, the time to leave a small fixed ball around the original fit grows with inverse temperature and the logarithm of the inverse initialization scale. In the sequential limit the coefficient is $2^{2/N}/(N-1)$ at depth $N$. The proof also identifies the slow motion of the two missing entries at any fixed regular fit. [Exact depth-two clock](docs/thermal-depth-two.md) · [Escape at greater depths](docs/thermal-small-initialization.md) · [Slow equation and first exit](docs/thermal-regular-flow.md) · [Scaled rotations at fixed temperature](docs/thermal-scaled-rotations.md)

**Which rank-one starts reach zero training loss?** Train a balanced two-by-two linear network using only the two diagonal entries, both targeted to one. At every depth of at least two, the written proof gives a necessary and sufficient condition on the starting singular vectors and the exact two missing entries at convergence. A numerical replay integrates the original layer equations at depths two, three and five. [Endpoint theorem and proof](docs/rank-one-flow.md) · [Numerical replay](examples/rank_one_flow.py)

## Two Hadamard questions

An $m$-modular Hadamard matrix of order $n$ is a square matrix $H$ of signs such that $HH^{\mathsf T}\equiv nI\pmod m$. Equivalently, the inner product of any two distinct rows is divisible by $m$.

Jeffery Kline released *Modular Hadamard matrices at large orders* on 21 November 2026. His Theorem D gives Kuperberg’s classification for odd primes $p\not\equiv1\pmod8$, and his Theorem E includes modulus 128 at all sufficiently large multiples of four. Our public release followed on 27 November. [Kline’s archived paper](https://doi.org/10.5281/zenodo.24421216) · [Dated release](https://github.com/jeff-kline/modular-hadamard-large-orders/releases/tag/v0.1.0)

| Question | Result | Lean proof |
| --- | --- | --- |
| Kuperberg’s Conjecture 5.1 | The all-prime Lean proof includes the remaining class $p\equiv1\pmod8$. For all large orders the criterion is that $n$ is even or a square modulo $p$, including zero. | [Prime-modulus classification](Unsolved/Papers/HadamardPrimeAsymptotic.lean) |
| Hadamard survey, Problem 10 | The Lean proof covers **every** positive multiple of four, including the finite range left by Kline’s asymptotic theorem. Li posted a same-day claim for moduli 128 and 256. [Li’s record](https://doi.org/10.5281/zenodo.24590879) | [Modulus 128](Unsolved/Papers/HadamardMod128.lean) |

Both statements have complete Lean proofs. The proof guide gives the constructions and their relationship to earlier work. [Proof guide](docs/proofs.md) · [Kuperberg’s paper](https://arxiv.org/abs/1409.0148) · [Hadamard survey](https://arxiv.org/html/2610.27175v2#S5.SS4)

## Existence at arbitrary moduli

For **every fixed positive modulus** $M$, every sufficiently large multiple of four admits an $M$-modular Hadamard matrix. The threshold may depend on $M$. Kline’s Theorem G allowed the required power of two dividing the order to depend on $M$, and Theorem H treated restricted progressions. The Lean proof now includes the finite-field construction of Xia, Xia, Seberry and Zuo used in the original derivation. The result holds for every fixed positive modulus. The stronger conjecture covering every multiple of four remains open in general. [Paper (PDF)](research/modular-hadamard/asymptotic-modular-hadamard.pdf) · [LaTeX source](research/modular-hadamard/asymptotic-modular-hadamard.tex) · [Unconditional Lean proof](Unsolved/Papers/HadamardAllModuliUnconditional.lean) · [Written proof and prior work](search/Wiki2/hadamard_all_moduli.md) · [Finite-field construction](search/Wiki2/xia_difference_sets_blueprint.md)

For moduli **17, 19, 23 and 36**, the construction covers every positive multiple of four. Kline’s earlier large-order results for these moduli are credited in the proofs. [Modulus 17](Unsolved/Papers/HadamardModSeventeen.lean) · [Modulus 19](Unsolved/Papers/HadamardModNineteen.lean) · [Modulus 23](Unsolved/Papers/HadamardModTwentyThree.lean) · [Modulus 36](Unsolved/Papers/HadamardModThirtySix.lean)

For moduli formed from any three of nine specified primes with arbitrary exponents, Lean also verifies which large orders occur, including after multiplication by any odd factor supported on primes congruent to three modulo four. For example, every sufficiently large even order occurs modulo $5^a13^b17^c$. [Classification for all 84 triples](docs/prime-powers.md) · [Lean catalogue](Unsolved/Papers/HadamardJointCatalogue.lean)

## Reproduce the results

Install Elan and Python 3.10 or newer. From the repository root, the following commands download the pinned Mathlib cache, build the proofs, replay all project modules through Lean’s kernel checker, check the integer matrices at orders 108, 252 and 1452, and run the exact matrix-completion examples.

```sh
lake exe cache get
bash scripts/check.sh
```

To check just the sparse-completion results with the Python standard library, run `python3 examples/sparse_completion.py`.

To classify a four-row pattern, pass one integer per column to `python3 examples/four_row_classifier.py`. Set bit 0 for the first row through bit 3 for the fourth. For example, `python3 examples/four_row_classifier.py 7 11 13 14` returns `bad` for the four-by-four pattern with its diagonal missing. Running it without arguments checks the full catalogue.

To check the almost-complete-column decision examples and the binary bordered cycles, run

```sh
uv run --no-project --python 3.12 --with sympy==1.14.0 --with z3-solver==5.4.1.0 python examples/almost_complete_column.py
```

The four-observations-per-row witnesses use exact rational arithmetic. The three additional four-row checks use Z3 to test real feasibility of the obstruction examples.

```sh
python3 examples/four_observations_per_row.py
python3 examples/universal_anchored_masks.py
uv run --no-project --python 3.12 --with z3-solver==5.4.1.0 python examples/sparse_paths.py
uv run --no-project --python 3.12 --with z3-solver==5.4.1.0 python examples/four_row_check.py
uv run --no-project --python 3.12 --with z3-solver==5.4.1.0 python examples/four_row_two_triples.py
uv run --no-project --python 3.12 --with z3-solver==5.4.1.0 python examples/four_row_three_triples.py
```

The two-value reduction uses exact arithmetic in the quadratic number field containing the golden ratio.

```sh
uv run --no-project --python 3.12 --with sympy==1.14.0 python examples/two_observation_values.py
```

The network experiments run separately. The first two integrate the balanced layer equations or compare the endpoint laws to Gaussian draws. The last two check the deeper-network limit and its error distribution. With uv and Python 3.12, run these commands from the repository root.

```sh
uv run --no-project --python 3.12 --with numpy==1.26.4 python examples/rank_one_flow.py
uv run --no-project --python 3.12 --with numpy==1.26.4 python examples/depth_two_gaussian.py
uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/deep_small_initialization.py
uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/gaussian_error_tails.py
```

The temperature experiments use the same pinned NumPy and SciPy environment.

```sh
uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_regular_flow.py
uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_depth_two.py
uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_small_initialization.py
uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_scaled_rotations.py
uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_fixed_two.py
uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_fixed_deep.py
uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_bounded_basins.py
uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_wide_blocks.py
uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_singular_escape.py
uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_generic_spectrum.py
uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_transverse.py
uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 python examples/thermal_deep_profiles.py
uv run --no-project --python 3.12 --with sympy==1.14.0 --with z3-solver==5.4.1.0 python examples/thermal_polar_certificates.py
uv run --no-project --python 3.12 --with numpy==1.26.4 --with scipy==1.15.3 --with sympy==1.14.0 --with z3-solver==5.4.1.0 python examples/thermal_polar_endpoints.py
```

For a smaller first check, build and replay the proof of the prime-modulus classification.

```sh
lake build Unsolved.Papers.HadamardPrimeAsymptotic
lake env leanchecker -v Unsolved.Papers.HadamardPrimeAsymptotic
```

The matrix example also runs on its own with `python3 examples/hadamard_matrices.py`. It uses Python’s standard library and tests every pair of distinct rows. Lean 4.33.1 and the dependency revisions are pinned. Sources and terms for the published numerical witnesses are listed separately. [Toolchain](lean-toolchain) · [Dependency lockfile](lake-manifest.json) · [Attribution](THIRD_PARTY.md)

This release is available for independent review. A formal proof establishes the precise statement in its Lean file. Historical priority is a separate question.

Original proofs, documentation, and scripts are released under the [MIT License](LICENSE). The [attribution notice](THIRD_PARTY.md) lists separately licensed data.
