import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
STATUS: PARTIAL

# Finite obstructions for a putative order-34 modular Hadamard matrix

The matrix argument in `search/Wiki2/hadamard_mod_18_order34.md` produces
a square product of two integer block eigenvalues, and, at equal block
sizes, an integral representation of 322 as a sum of two squares. This
module verifies the two arithmetic exclusions.
-/

namespace HadamardMod18Order34

/-- The determinant square test permits only equal groups. Includes k = 0. -/
theorem balanced {k z : ℕ} (hk : k ≤ 34)
    (h : z^2 = (16 + 18*k)*(16 + 18*(34-k))) : k = 17 := by
  have test : ∀ k : Fin 35,
      Nat.sqrt ((16+18*k.val)*(16+18*(34-k.val)))^2 =
        (16+18*k.val)*(16+18*(34-k.val)) → k.val = 17 := by decide +kernel
  have root := congrArg Nat.sqrt h
  rw [sq, Nat.sqrt_eq] at root
  exact test ⟨k, by omega⟩ (by simpa [← root] using h)

/-- No integral column-group sums have the required norm. -/
theorem not_sum_two_squares (x y : ℤ) : x^2 + y^2 ≠ 322 := by
  intro h
  have residues : ∀ a b : ZMod 7, a^2+b^2=0 → a=0 ∧ b=0 := by decide +kernel
  have hcast := congrArg (fun z : ℤ => (z : ZMod 7)) h
  push_cast at hcast
  have hzero : (322 : ZMod 7) = 0 := by decide
  rw [hzero] at hcast
  obtain ⟨hx,hy⟩ := residues _ _ hcast
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 7).mp hx
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 7).mp hy
  rw [ha,hb] at h
  norm_num at h
  have heq : 49*(a^2+b^2) = 322 := by linarith only [h]
  omega

#print axioms balanced
#print axioms not_sum_two_squares

end HadamardMod18Order34
