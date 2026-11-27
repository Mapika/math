import Mathlib.Tactic

/-!
# Separation of two observations on the nonnegative affine segment

After scaling a positive anchor column to ones, each column in a
nonnegative rank-two completion is affine in a common row parameter.
The results below check the two inequalities used to recover an acyclic
partition, including when all four relevant entries are perturbed.
They are arithmetic steps in the reduction described in
`docs/anchored-pairs.md`.
-/

namespace AnchoredPairSeparation

def value (a b t : ℝ) : ℝ := (1 - t) * a + t * b

private theorem left_bound (a b s t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1/2) :
    value a b s ≤ 2 * value a b t := by
  have h₁ : 0 ≤ 1 + s - 2*t := by linarith
  have h₂ : 0 ≤ 2*t - s := by linarith
  unfold value
  nlinarith only [mul_nonneg h₁ ha, mul_nonneg h₂ hb]

/-- A ratio greater than two imposes opposite strict orders on the two halves. -/
theorem half_orders (a b s t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (gap : 2 * value a b s < value a b t) :
    (s ≤ 1/2 → s < t) ∧ (1/2 ≤ s → t < s) := by
  constructor
  · intro hs
    by_contra! reversed
    exact (not_lt_of_ge (left_bound a b t s ha hb ht0 reversed hs)) gap
  · intro hs
    by_contra! reversed
    have reflected := left_bound b a (1-t) (1-s) hb ha
      (by linarith) (by linarith) (by linarith)
    unfold value at gap reflected
    nlinarith only [gap, reflected]

/-- The error tolerance applies to both the observed pair and its two anchor entries. -/
theorem perturbed_pair (low high anchorLow anchorHigh : ℝ)
    (hl : |low - 1| ≤ 1/10) (hh : |high - 3| ≤ 1/10)
    (hal : |anchorLow - 1| ≤ 1/10) (hah : |anchorHigh - 1| ≤ 1/10) :
    2 * (low / anchorLow) < high / anchorHigh := by
  obtain ⟨_, hlu⟩ := abs_le.mp hl
  obtain ⟨hhl, _⟩ := abs_le.mp hh
  obtain ⟨hall, _⟩ := abs_le.mp hal
  obtain ⟨hahl, hahu⟩ := abs_le.mp hah
  have low_bound : low / anchorLow ≤ 11 / 9 := by
    apply (div_le_iff₀ (show 0 < anchorLow by linarith)).2
    linarith
  have high_bound : 29 / 11 ≤ high / anchorHigh := by
    apply (le_div_iff₀ (show 0 < anchorHigh by linarith)).2
    linarith
  linarith

#print axioms half_orders
#print axioms perturbed_pair

end AnchoredPairSeparation
