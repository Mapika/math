# Several arbitrary prime powers in the modular Hadamard order spectrum

Choose up to three primes from $5,13,17,29,37,41,61,101,113$. Let $K$ be a product of arbitrary powers of the chosen primes, and let every prime divisor of the odd integer $Q$ be three modulo four. At the fixed modulus $M=KQ$, the following table classifies all orders above a threshold depending on $M$.

| Order | Condition for existence |
|---|---|
| A multiple of four | Always |
| Two modulo four | For each prime power $t^e$ exactly dividing $Q$, either $t^e$ divides the order or the exponent of $t$ in the order is even |
| Odd | The order is a square residue modulo $M$, allowing zero and nonunit squares |

In particular, for $M=5^a13^b17^c$, every sufficiently large even order occurs, for any nonnegative $a,b,c$. Among even orders, taking an extra factor of nine excludes precisely the large orders two modulo four which have exactly one factor of three. [Catalogue and formal theorem](../Unsolved/Papers/HadamardJointCatalogue.lean)

An ordinary periodic Golay pair of length $2p$ gives an odd order multiplier congruent to $2p$ modulo $M$. The independent multiplier congruent to two makes $p$ itself available up to a square factor. For each prime dividing $K$, the multiplier at that prime supplies an odd valuation when one is needed. It is a unit at every other prime of $KQ$. Its effect on the unit square classes at the other primes must be corrected simultaneously. [Earlier single-prime proof and source data](../Unsolved/Papers/HadamardGolayMixedSpectrum.lean) · [Joint multiplier proof](../Unsolved/Papers/HadamardJointGolay.lean)

For a list of primes containing the factors of $K$, record for each available unit multiplier whether it is a square at each prime. If products of these multipliers attain every possible list of square and nonsquare values, they correct all of the unit classes at once. Squares lift to the required odd prime powers, and the Chinese remainder theorem chooses their roots simultaneously. At primes dividing $Q$, signed squares give both unit classes and all permitted valuations. The existing propagation theorem fills each occupied order class above a finite threshold. The two obstructions in the table already follow from the determinant and the prime-power order obstruction. [Formal character test](../Unsolved/Papers/HadamardJointCharacters.lean) · [Underlying obstructions](../Unsolved/Papers/HadamardCompositeEvenSpectrum.lean)

For example, the multipliers represented by $2$ and $17$ suffice at $5$ and $13$. Both primes see $2$ as a nonsquare, whereas $17$ is a nonsquare modulo five and a square modulo thirteen. The fifteen certificates in the Lean catalogue cover every one of the 84 distinct triples of the nine primes. Each certificate checks the character vectors of actual products. Statements about arbitrary prime-power exponents use the general proof after this finite step. [Published periodic pairs](https://arxiv.org/abs/2408.15611) · [Larger pairs](https://arxiv.org/abs/1310.5773)
