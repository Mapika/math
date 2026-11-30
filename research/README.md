# Proofs of open questions

The entries below give the original questions, our conclusions, and the extent of formal verification. Each was checked internally. External peer review and priority remain open.

| Question | Result | Proof and verification |
| --- | --- | --- |
| David Boyd’s 1993 prediction for the Shallit sequence starting at 3 and 8 | No homogeneous linear recurrence with rational coefficients holds on any tail. The proof also covers Wilson’s ceiling rule. | [Written proof, exact certificates and independent implementations](shallit/README.md) |
| Boyd’s equation (13) for the floor sequence starting at $a,a^2+1$ | The proposed generating function holds exactly for the positive integers $a\ge4$. For starters $a,ka^2+1$ with $a\ge5$, an explicit cutoff determines whether the least eventual order is seven or eight. | [Equation (13)](boyd-floor/equation-13/degree-seven.md) · [Two-parameter proof](boyd-floor/two-parameters/two-parameter.md) · [Independent check](boyd-floor/two-parameters/audit/review.md) |
| Boyd’s proposed degree-23 formula for $a,a^2-a+1$ when $a\ge2849$ | For every $a\ge9$ the formula first overshoots by one at index 18. The disproof for every such $a$ is formalized in Lean. | [Written proof](boyd-floor/degree-23/large-parameter.md) · [Lean theorem](boyd-floor/degree-23/Unsolved/Direct/BoydSeriesUniform.lean) · [Independent check](boyd-floor/degree-23/audit/review.md) |
| Chen and Lin’s Problem 6.2 on changes of direction in oriented paths | The limiting proportion is $1/2-2/\pi^2$. Ma and Zhang previously established convergence. The manuscript proves the value. Lean checks the finite matrix inequalities used in the lower bound. | [Paper (PDF)](tournament-paths/TournamentFlipThreshold.pdf) · [Proof and certificates](tournament-paths/tournament_flip_exact.md) |
| Aloui, Jamet, Kaneko, Kopecki, Popoli and Stoll’s finiteness conjecture at binary weight 15 | Splitting the authors’ 80-bit example yields infinitely many odd $n$ for which $n$ and $n^2$ both have fifteen ones in binary. The weight-14 case remains open in this work. | [Construction](binary-weight-15/weight-fifteen.md) · [Full Lean proof](binary-weight-15/WeightFifteen.lean) · [Integer check](binary-weight-15/check.py) |

The Shallit archive also includes the [Lean classification for strict downward rounding](shallit/related/strict/README.md), the [first failure of Boyd’s proposed Shallit quartic](boyd-floor/shallit-quartic/first-mismatch.md), and a [lower bound of 131 on the order of any eventual recurrence for the next seed, 4 and 15](shallit/four/README.md). The last question remains open.

The [modular Hadamard proofs](../search/Wiki2/hadamard_all_moduli.md) establish existence at sufficiently large multiples of four for every fixed positive modulus, with the finite-field input formalized. The [repository overview](../README.md#existence-at-arbitrary-moduli) links four individual moduli for which every positive multiple of four is covered.
