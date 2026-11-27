import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-!
# Propagation of modular Hadamard seeds by coprime steps

Kuperberg's Conjecture 5.1 concerns all sufficiently large admissible orders
at a fixed prime modulus (https://doi.org/10.1002/jcd.21522).
If a seed in one residue class can be extended by `m*a` and `m*b`, where
`a` and `b` are coprime, the classical two-generator Frobenius theorem
gives the explicit threshold `seed + m*(a-1)*(b-1)`. The predicate on
orders can be arbitrary. A finite collection of class thresholds then gives
one threshold valid on their union.
-/

namespace HadamardSemigroup

private theorem same_residue {seed r m : ℕ} (h : seed ≡ r [MOD m]) (x : ℕ) :
    seed + m*x ≡ r [MOD m] := by
  simpa [Nat.ModEq] using h

private theorem iterate_step {P : ℕ → Prop} {seed r m a : ℕ}
    (hr : seed ≡ r [MOD m]) (hs : P seed)
    (step : ∀ n, n ≡ r [MOD m] → P n → P (n+m*a)) :
    ∀ j : ℕ, P (seed + m*(j*a)) := by
  intro j
  induction j with
  | zero => simpa using hs
  | succ j ih =>
    have h := step _ (same_residue hr (j*a)) ih
    convert h using 1; ring

/-- A fixed seed and two coprime step factors cover their entire residue
class from the Frobenius conductor onward. A unit step factor gives the
seed itself as the threshold. -/
theorem coprime_steps {P : ℕ → Prop} {m r seed a b : ℕ}
    (hm : 0 < m) (hab : a.Coprime b) (hr : seed ≡ r [MOD m]) (hs : P seed)
    (step_a : ∀ n, n ≡ r [MOD m] → P n → P (n+m*a))
    (step_b : ∀ n, n ≡ r [MOD m] → P n → P (n+m*b))
    (n : ℕ) (hn : seed + m*((a-1)*(b-1)) ≤ n) (hnr : n ≡ r [MOD m]) : P n := by
  have hsle : seed ≤ n := by omega
  obtain ⟨j,rfl⟩ := (Nat.modEq_iff_exists_eq_add hsle).mp (hr.trans hnr.symm)
  have hsize : (a-1)*(b-1) ≤ j := by
    have hprod : m*((a-1)*(b-1)) ≤ m*j := by omega
    exact Nat.le_of_mul_le_mul_left hprod hm
  obtain ⟨x,y,hxy⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le a b j
    (by simp [hab.gcd_eq_one]) (by simpa [Nat.pred_eq_sub_one] using hsize)
  have hA := iterate_step hr hs step_a x
  have hB := iterate_step (same_residue hr (x*a)) hA step_b y
  rw [← hxy]
  convert hB using 1; ring

/-- Combine the individual thresholds for any set of residues modulo `m`. -/
theorem finite_class_threshold {P : ℕ → Prop} {m : ℕ} (hm : 0 < m)
    (allowed : Fin m → Prop)
    (per_class : ∀ r : Fin m, allowed r →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ≡ r.val [MOD m] → P n) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → allowed ⟨n % m, Nat.mod_lt n hm⟩ → P n := by
  classical
  have h : ∀ r : Fin m, ∃ N : ℕ, ∀ n : ℕ,
      N ≤ n → n ≡ r.val [MOD m] → allowed r → P n := by
    intro r
    by_cases ha : allowed r
    · obtain ⟨N,hN⟩ := per_class r ha
      exact ⟨N, fun n hn hr _ => hN n hn hr⟩
    · exact ⟨0, fun _ _ _ h' => (ha h').elim⟩
  choose threshold hthreshold using h
  refine ⟨Finset.univ.sup threshold, ?_⟩
  intro n hn ha
  let r : Fin m := ⟨n % m, Nat.mod_lt n hm⟩
  apply hthreshold r n ((Finset.le_sup (f := threshold) (Finset.mem_univ r)).trans hn) _ ha
  simp [Nat.ModEq,r]

#print axioms coprime_steps
#print axioms finite_class_threshold

end HadamardSemigroup
