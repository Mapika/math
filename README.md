# Matrix completion, deep linear networks and modular Hadamard matrices

Mathematical research by Mark Marosi and GPT, a human–AI collaboration. The collection includes written proofs, Lean certificates and executable checks.

## Matrix completion

**How many observations per column make a nonnegative rank-two fit hard?** If all observations are positive and each column has at most two, a positive completion of rank at most two always exists. Allowing three makes exact feasibility NP-hard, even with only the values 1 and 3, at most five observations per row, and a guaranteed signed rank-two fit. A second reduction with at most nineteen observations per row gives a uniform error gap. It is NP-hard to distinguish an exact positive fit from data for which every pair of nonnegative factors of inner dimension two misses some observed entry by more than 0.01. Both reductions have written proofs. The Python example checks small witnesses and the arithmetic behind the gap using exact fractions. [Two-versus-three threshold](docs/sparse-completion.md) · [Error-gap proof](docs/sparse-completion-gap.md) · [Exact checks](examples/sparse_completion.py)

**How hard is an exact fit with two nonnegative factors?** Suppose one column is completely observed and every other column gives just two values. Deciding whether two nonnegative factors fit the data is NP-complete, even when the observations are all 1 or 3 and a signed two-factor fit always exists. The proof encodes a graph-coloring problem and gives an explicit criterion for four rows. Lean checks the two inequalities used in the reduction. [Hardness proof and graph criterion](docs/anchored-pairs.md) · [Lean inequalities](Unsolved/Papers/AnchoredPairSeparation.lean) · [Four-row enumeration](examples/anchored_pairs.py)

**Which missing values allow two nonnegative factors?** For a matrix with three rows and any finite number of columns, two configurations characterize when positive observations can force a negative entry in every real completion of rank at most two. On a three-by-four matrix, 3,886 of the 4,096 observation patterns always allow a nonnegative completion whenever a real one exists. The written proof covers every width. Lean certifies the seven-column counterexample. [Classification and proof](docs/positive-completion.md) · [Lean certificate](Unsolved/Papers/PositiveCompletionObstruction.lean) · [Exact enumeration](examples/positive_completion.py)

## Deep linear networks

**What does depth change in the entries a network never sees?** Train a balanced two-by-two linear network to fit two diagonal ones, starting from a small Gaussian product. At depth two, half of the limiting completions have rank one. At every greater depth they all have rank one with probability one. These are limits as the initialization shrinks after training. A separate theorem gives the training basin at any fixed scale, including exceptional starting matrices that miss one or both targets. These results address the zero-temperature questions in a problem proposed by Rodrigo Treviño, based on work of Govind Menon. [Original problem](https://github.com/Math-for-AI-Safety/MAIS/issues/32) · [Depth two](docs/depth-two-gaussian.md) · [Greater depths](docs/deep-small-initialization.md) · [Basins](docs/training-basins.md)

**How does the smaller singular value behave on average?** At depths three and four, for almost every fixed positive-determinant Gaussian draw, the smaller trained singular value is asymptotic to a finite coefficient times the initialization scale. The average over those draws divided by the scale tends to infinity. The proof gives the tail constant and the exact moment threshold at every depth greater than two. [Gaussian singular-value law and proof](docs/gaussian-error-tails.md) · [Distribution replay](examples/gaussian_error_tails.py)

**How long does a weak entropy term keep the network near its original fit?** At every depth of at least two and along almost every Gaussian initialization direction, the time to leave a small fixed ball around the original fit grows with inverse temperature and the logarithm of the inverse initialization scale. In the sequential limit the coefficient is $2^{2/N}/(N-1)$ at depth $N$. The proof also identifies the slow motion of the two missing entries at any fixed regular fit. [Exact depth-two clock](docs/thermal-depth-two.md) · [Escape at greater depths](docs/thermal-small-initialization.md) · [Slow equation and first exit](docs/thermal-regular-flow.md) · [Scaled rotations at fixed temperature](docs/thermal-scaled-rotations.md)

**Which rank-one starts reach zero training loss?** Train a balanced two-by-two linear network using only the two diagonal entries, both targeted to one. At every depth of at least two, the written proof gives a necessary and sufficient condition on the starting singular vectors and the exact two missing entries at convergence. A numerical replay integrates the original layer equations at depths two, three and five. [Endpoint theorem and proof](docs/rank-one-flow.md) · [Numerical replay](examples/rank_one_flow.py)

## Two Hadamard questions

An $m$-modular Hadamard matrix of order $n$ is a square matrix $H$ of signs such that $HH^{\mathsf T}\equiv nI\pmod m$. Equivalently, the inner product of any two distinct rows is divisible by $m$.

| Question | Result | Lean proof |
| --- | --- | --- |
| Kuperberg’s Conjecture 5.1 | Fix an odd prime $p$. For every sufficiently large $n$, a $p$-modular Hadamard matrix exists exactly when $n$ is even or a square modulo $p$. | [Prime-modulus classification](Unsolved/Papers/HadamardPrimeAsymptotic.lean) |
| Hadamard survey, Problem 10 | A 128-modular Hadamard matrix exists at **every** positive order divisible by four. | [Modulus 128](Unsolved/Papers/HadamardMod128.lean) |

Both statements have complete Lean proofs. The proof guide gives the constructions and their relationship to earlier work. [Proof guide](docs/proofs.md) · [Kuperberg’s paper](https://arxiv.org/abs/1409.0148) · [Hadamard survey](https://arxiv.org/html/2610.27175v2#S5.SS4)

## Existence at arbitrary moduli

For **every fixed positive modulus** $M$, every sufficiently large multiple of four admits an $M$-modular Hadamard matrix. The threshold may depend on $M$. The Lean proof takes one published finite-field theorem of Xia, Xia, Seberry and Zuo as an explicit hypothesis, `XiaDifferenceSets`. A separate Lean proof covers all sufficiently large multiples of **eight** at every fixed modulus without that hypothesis. The ordinary Hadamard conjecture, which requires exact integer orthogonality, remains open. [Written proof](docs/all-moduli.md) · [Exact hypothesis and theorem](Unsolved/Papers/HadamardAllModuliInputs.lean) · [Multiples of eight](Unsolved/Papers/HadamardEightAsymptotic.lean)

For moduli formed from any three of nine specified primes with arbitrary exponents, Lean also verifies which large orders occur, including after multiplication by any odd factor supported on primes congruent to three modulo four. For example, every sufficiently large even order occurs modulo $5^a13^b17^c$. [Classification for all 84 triples](docs/prime-powers.md) · [Lean catalogue](Unsolved/Papers/HadamardJointCatalogue.lean)

## Reproduce the results

Install Elan and Python 3.10 or newer. From the repository root, the following commands download the pinned Mathlib cache, build the proofs, replay all project modules through Lean’s kernel checker, check the integer matrices at orders 108, 252 and 1452, and run the exact matrix-completion examples.

```sh
lake exe cache get
bash scripts/check.sh
```

To check just the sparse-completion results with the Python standard library, run `python3 examples/sparse_completion.py`.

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
```

For a smaller first check, build and replay the proof of the prime-modulus classification.

```sh
lake build Unsolved.Papers.HadamardPrimeAsymptotic
lake env leanchecker -v Unsolved.Papers.HadamardPrimeAsymptotic
```

The matrix example also runs on its own with `python3 examples/hadamard_matrices.py`. It uses Python’s standard library and tests every pair of distinct rows. Lean 4.33.1 and the dependency revisions are pinned. Sources and terms for the published numerical witnesses are listed separately. [Toolchain](lean-toolchain) · [Dependency lockfile](lake-manifest.json) · [Attribution](THIRD_PARTY.md)

This release is available for independent review. A formal proof establishes the precise statement in its Lean file. Historical priority is a separate question.

Original proofs, documentation, and scripts are released under the [MIT License](LICENSE). The [attribution notice](THIRD_PARTY.md) lists separately licensed data.
