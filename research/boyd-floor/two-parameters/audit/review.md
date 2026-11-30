# Independent internal review of the two-parameter truncate sequences

30 November 2026. **PASS** for the exact submitted theorem. This is a new written result for all positive k when a≥5 and a complete criterion for the proposed degree-seven generating function at all positive seeds. Boyd’s larger suggestion of an alternative recurrence for each fixed seed and large k remains partly unresolved for small a. The named winning family for a=1 is geometric. No Lean certificate or external review accompanied this proof.

## Primary sources and prior art

Boyd defines T as rounding down and writes the expected series F(x)/(1−kxF(x)) for second starter ka²+1 immediately after (13). The text predicts a different recurrence at large k without specifying it. Both conventions and the extent of the prediction match the reviewed paper. Boyd’s 1996 addendum concerns the criterion on p. 336. Cantor’s family theorem, including its p and q parameterization, uses nearest-integer rounding. Boyd’s 1986 criteria and the Ekhad–Sloane–Zeilberger example tests give no uniform transition found here. The signed single-parameter proof supplies the k=1 benchmark. Further searches included the literal seed, floor, truncate, generating function, degree, arXiv, GitHub and Zenodo. The upstream all-state title query for A275904 returns open #124789 and closed #72320, on the separate seed (6,31). No previous uniform proof or independent source for the degree-eight answer located. [1993 chapter, p. 338](https://doi.org/10.1093/oso/9780198536680.003.0025) · [Annotated chapter, p. 7](https://www.researchgate.net/publication/262181133_Linear_recurrence_relations_for_some_generalized_Pisot_sequences_-_annotated_with_corrections_and_additions) · [Cantor 1976](https://www.numdam.org/article/ASENS_1976_4_9_2_283_0.pdf) · [Ekhad–Sloane–Zeilberger](https://arxiv.org/abs/1609.05570) · [Single-parameter benchmark](../../equation-13/degree-seven.md)

## Sharp boundary

I extracted c₀ through c₇ directly by expanding the geometric series in kxF. The coefficients of J=c₆²−c₅c₇ in ascending powers of k are

    1
    2a+3
    3a²+8a−1
    4a³+3a²−4
    3a⁴−6a³+6a²−8a+5
    −4a³+5a²−1

The sign sequence is +++++− for every integral a≥4. Descartes’ rule gives a single positive root, since the endpoints also have opposite signs. My exact finite-difference checks on the integer orthant verify the five earlier floor identities, both strict size bounds at J, and the sharp thresholds on all four residue classes a≥36. An exhaustive calculation of the transition for 4≤a≤35 independently recovers precisely the upward corrections 4,6,7,10,14,18,22,26,30,34. The literal difference G₇−G₆=−x⁷/(D₆D₇) fixes both sign and index of the first miss.

## All-index propagation

The main potential failure is that a strict error bound from finite coefficient checks might be lost at feedback weight one, in particular on the included edge b=1. The factorization D=(1−qx)R is valid for any one of the indicated positive roots. Synthetic division yields r_l=−h and r_j=y r_{j+1}−h for j≥3, r₂=y r₃, r₁=y r₂+h. I used Newton reciprocal-series iteration to obtain 1/R. Independent integer rectangle bounds (signed monomial minima on dyadic boxes, with a cleared binomial expansion on an unresolved small box) checked all inequalities across the continuous parameter rectangles and b=1. The degree-seven branch needed 81 sign checks on 1,104 terminal boxes at maximum depth 7. The degree-eight branch needed 70 checks on 364 boxes at maximum depth 6. Monomial factors divided out in each check are strictly positive in the specified domain.

For P=1−RT, the coefficient at m+1 equals w_{m+1}. At m+2 through s=m+l all terms come from r_i with i≥2 times positive w_{j−i}, with the negative sign. Each lag therefore has positive weight. Since R(1)T(1)≥0, the sum is ≤1, even when D(1)=0. The recurrence for w comes from (1−P)w=T. Starting at s+2 its lowest input index is 2. For d, starting at s+6 the smallest input index is 6. Strict positivity and the strict upper cap persist at unit total weight. With c≥a and k≥1, the square correction is strictly less than 1/(4k²a)≤1/16. This proves each tail floor update with strict margin, for the correct coefficient sequence selected at output 7. The author's checker also passed both branches.

## Other attacks

At a=1 the literal sequence is geometric. For a=2,3 the positive root on each side of 1/(ka) gives two poles of G₆ inside the unit disk by coprimality. Integer growth u_{n+1}≥ka u_n holds inductively; the decreasing ratios converge to L≥2. The sum of their subsequent drops gives r_n−L≤2/u_{n+1}, hence the one-step additive error is at most 1. Telescoping u_n/L^n gives a positive limit and a bounded tail correction in u_n=C L^n+O(1). The actual series thus has at most one pole inside the disk. In the margin at a=4 the deciding window still rules out G₆ for all k≥4, independently of any candidate for later terms. For all proven rational generating functions F_l/D_l, the identity D_l+kxF_l=1 also forbids cancellation after any finite prefix change, proving the asserted minimal eventual order.

For a separate stress test I computed 645 actual sequences through index 150, including both sides of the discontinuities and starters exceeding 10²⁰. These samples supplement the uniform inequalities.

## Artifacts

- two-parameter.md SHA-256 f23520f36f6881aaab0b33f741d3cbc934e75dfb0bf7bdedf612c2bdbddff23e
- check.py SHA-256 62e229ccee54bb13f2d64ed9daaa6fcbaf2d1cdf5841eaf3bb9b9e8bd7d0ace5
- Independent verify.py SHA-256 3b4db3b1f6093942eea2930068e4e938e5e38983a5b990eb5e933e153ee7c73a

Reproduce the two runs with Python and python-flint 0.8.0, with assertions enabled.
