import Unsolved.Papers.HadamardMaskCheck

/-!
# Cyclic autocorrelations on multiplier orbits

A unit fixing four cyclic sign words also fixes their autocorrelation sum.
The reflected certificate stores a rank at each displacement. Multiplication
by the unit decreases every positive rank, so only rank-zero displacements
require a population count. This implements a symmetry reduction for the
modulus-128 certificates.
-/

namespace HadamardMaskOrbit

open HadamardGoethalsSeidel HadamardMaskCheck
open scoped BigOperators

/-- An entry in a packed table of fixed-width unsigned integers. -/
def rankAt (width ranks s : ℕ) : ℕ := (ranks >>> (width*s)) % 2^width

/-- Sum of integer signed autocorrelations. -/
def fourScore (n a b c d s : ℕ) : ℤ :=
  autocorr n a s + autocorr n b s + autocorr n c s + autocorr n d s

/-- The permutation of cyclic indices induced by a unit. -/
def perm {n : ℕ} [NeZero n] (g h : Fin n) (hinv : g*h = 1) :
    Fin n ≃ Fin n where
  toFun x := g*x
  invFun x := h*x
  left_inv x := by
    change h*(g*x) = x
    rw [← mul_assoc, mul_comm h g, hinv, one_mul]
  right_inv x := by
    change g*(h*x) = x
    rw [← mul_assoc, hinv, one_mul]

private theorem score_mul {n : ℕ} [NeZero n] (a : ℕ) (g h : Fin n) (hinv : g*h = 1)
    (hw : ∀ i : Fin n, a.testBit (g*i).val = a.testBit i.val) (s : Fin n) :
    autocorr n a (g*s).val = autocorr n a s.val := by
  have inv (i : Fin n) : (maskWord a (g*i) : ZMod 0) = maskWord a i := by
    simp only [maskWord, hw]
  have hc : corr (maskWord a : Fin n → ZMod 0) (maskWord a) (g*s) =
      corr (maskWord a) (maskWord a) s := by
    unfold corr
    rw [← (perm g h hinv).sum_comp (fun t => maskWord a t * maskWord a (t+g*s))]
    change (∑ t : Fin n, maskWord a (g*t) * maskWord a (g*t+g*s)) = _
    simp only [← mul_add, inv]
  simp only [corr_eq_score] at hc
  change (Int.cast (autocorr n a (g*s).val) : ℤ) = Int.cast (autocorr n a s.val) at hc
  simpa using hc

private theorem fourScore_mul {n : ℕ} [NeZero n] (a b c d : ℕ) (g h : Fin n)
    (hu : g*h = 1)
    (hw : ∀ i : Fin n, a.testBit (g*i).val = a.testBit i.val ∧
      b.testBit (g*i).val = b.testBit i.val ∧ c.testBit (g*i).val = c.testBit i.val ∧
      d.testBit (g*i).val = d.testBit i.val) (s : Fin n) :
    fourScore n a b c d (g*s).val = fourScore n a b c d s.val := by
  unfold fourScore
  rw [score_mul a g h hu (fun i => (hw i).1), score_mul b g h hu (fun i => (hw i).2.1),
    score_mul c g h hu (fun i => (hw i).2.2.1), score_mul d g h hu (fun i => (hw i).2.2.2)]

/-- A multiplier-orbit certificate for a cyclic sum with any integer target.
The four masks and the packed ranks are ordinary natural-number literals.
The finite hypotheses can all be discharged with `decide +kernel`. -/
theorem four_autocorr {n : ℕ} [NeZero n] (m a b c d : ℕ) (gen inv : Fin n) (width ranks : ℕ) (target : ℤ)
    (hu : gen*inv = 1)
    (hwords : ∀ i : Fin n,
      a.testBit (gen*i).val = a.testBit i.val ∧
      b.testBit (gen*i).val = b.testBit i.val ∧
      c.testBit (gen*i).val = c.testBit i.val ∧
      d.testBit (gen*i).val = d.testBit i.val)
    (hc : ∀ s : Fin n, s ≠ 0 →
      if rankAt width ranks s.val = 0 then fourScore n a b c d s.val % m = target % m
      else rankAt width ranks (gen*s).val < rankAt width ranks s.val) :
    ∀ s : Fin n, s ≠ 0 → (autocorr n a s.val + autocorr n b s.val +
      autocorr n c s.val + autocorr n d s.val) % m = target % m := by
  intro s
  change s ≠ 0 → fourScore n a b c d s.val % m = target % m
  induction s using (measure (fun s : Fin n => rankAt width ranks s.val)).wf.induction with
  | h s ih =>
    intro hs
    specialize hc s hs
    split at hc
    · exact hc
    · have hgs : gen*s ≠ 0 := fun hh => hs ((perm gen inv hu).injective (by
        change gen*s = gen*0
        simpa using hh))
      rw [← fourScore_mul a b c d gen inv hu hwords s]
      exact ih (gen*s) hc hgs

/-- The positions reached in a specified number of successive multiplications. -/
def orbitMask {n : ℕ} (g start : Fin n) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^start.val ||| orbitMask g (g*start) k

/-- The bit at zero, together with all supplied finite orbits. -/
def covered {n : ℕ} (g : Fin n) : List (Fin n × ℕ) → ℕ
  | [] => 1
  | (s,k)::rest => orbitMask g s k ||| covered g rest

private theorem orbit_sound {n : ℕ} (g : Fin n) (P : Fin n → Prop)
    (step : ∀ x, P x → P (g*x)) (s : Fin n) (k : ℕ) (y : Fin n)
    (hs : P s) (hy : (orbitMask g s k).testBit y.val = true) : P y := by
  induction k generalizing s with
  | zero => simp [orbitMask] at hy
  | succ k ih =>
    simp only [orbitMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq] at hy
    rcases hy with he | next
    · exact Fin.ext he ▸ hs
    · exact ih (g*s) (step _ hs) next

/-- A multiplier-stable property holds throughout a checked orbit cover. -/
theorem covered_sound {n : ℕ} [NeZero n] (g : Fin n) (P : Fin n → Prop)
    (step : ∀ x, P x → P (g*x)) (l : List (Fin n × ℕ)) (y : Fin n) (hy : y ≠ 0)
    (starts : ∀ c ∈ l, P c.1) (hit : (covered g l).testBit y.val = true) : P y := by
  induction l with
  | nil =>
    change (2^0 : ℕ).testBit y.val = true at hit
    simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hit
    exact (hy (Fin.ext hit.symm)).elim
  | cons c l ih =>
    rcases c with ⟨s,k⟩
    simp only [covered, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with here | later
    · exact orbit_sound g P step s k y (starts _ List.mem_cons_self) here
    · exact ih (fun a ha => starts a (List.mem_cons_of_mem _ ha)) later

/-- Compact alternative to the rank table. Each pair specifies a representative
and a number of steps. The bit mask of their union certifies exhaustive coverage. -/
theorem four_autocorr_of_cover {n : ℕ} [NeZero n] (m a b c d : ℕ) (g h : Fin n)
    (l : List (Fin n × ℕ)) (target : ℤ) (hu : g*h = 1)
    (hw : ∀ i : Fin n, a.testBit (g*i).val = a.testBit i.val ∧
      b.testBit (g*i).val = b.testBit i.val ∧ c.testBit (g*i).val = c.testBit i.val ∧
      d.testBit (g*i).val = d.testBit i.val)
    (hc : covered g l = 2^n-1)
    (ht : ∀ c' ∈ l, fourScore n a b c d c'.1.val % m = target % m) :
    ∀ s : Fin n, s ≠ 0 → (autocorr n a s.val + autocorr n b s.val +
      autocorr n c s.val + autocorr n d s.val) % m = target % m := by
  intro s hs
  apply covered_sound g (fun x => fourScore n a b c d x.val % m = target % m) _ l s hs ht
  · rw [hc, Nat.testBit_two_pow_sub_one, decide_eq_true s.isLt]
  · intro x hx
    simpa only [fourScore_mul a b c d g h hu hw] using hx

#print axioms four_autocorr_of_cover

#print axioms four_autocorr

end HadamardMaskOrbit
