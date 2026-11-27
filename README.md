# Modular Hadamard matrices

An AI-assisted collection of Lean 4 proofs about the orders at which modular Hadamard matrices exist. Each result below links to its formal statement and a human-readable proof. The [Lean source directory](Unsolved) contains the proofs and their supporting lemmas.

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

Install Elan and Python 3.10 or newer. From the repository root, the following commands download the pinned Mathlib cache, build the proofs, replay all project modules through Lean’s kernel checker, and check the integer matrices at orders 108, 252 and 1452.

```sh
lake exe cache get
bash scripts/check.sh
```

For a smaller first check, build and replay the proof of the prime-modulus classification.

```sh
lake build Unsolved.Papers.HadamardPrimeAsymptotic
lake env leanchecker -v Unsolved.Papers.HadamardPrimeAsymptotic
```

The matrix example also runs on its own with `python3 examples/hadamard_matrices.py`. It uses Python’s standard library and tests every pair of distinct rows. Lean 4.33.1 and the dependency revisions are pinned. Sources and terms for the published numerical witnesses are listed separately. [Toolchain](lean-toolchain) · [Dependency lockfile](lake-manifest.json) · [Attribution](THIRD_PARTY.md)

This release is available for independent review. A formal proof establishes the precise statement in its Lean file. Historical priority is a separate question.

Original proofs, documentation, and scripts are released under the [MIT License](LICENSE). The [attribution notice](THIRD_PARTY.md) lists separately licensed data.
