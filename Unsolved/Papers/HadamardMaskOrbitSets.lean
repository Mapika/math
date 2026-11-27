import Unsolved.Papers.HadamardMaskOrbit

/-!
# Sign words described by complete multiplier orbits

Each bit of a code selects one listed orbit. A unit preserves the word
whenever each selected walk returns to its starting point. This avoids
testing the same mask separately at every coordinate in a large catalogue.
-/

namespace HadamardMaskOrbit

open HadamardMaskCheck HadamardModular

private theorem orbit_append {n : ℕ} [NeZero n] (g s : Fin n) (k : ℕ) :
    orbitMask g s (k+1) = orbitMask g s k ||| 2^((g^k)*s).val := by
  induction k generalizing s with
  | zero => simp [orbitMask]
  | succ k ih =>
    rw [show orbitMask g s (k+1+1) = 2^s.val ||| orbitMask g (g*s) (k+1) by rfl,
      ih, ← Nat.or_assoc, pow_succ, mul_assoc]
    rfl

private theorem orbit_closed {n : ℕ} [NeZero n] (g s : Fin n) (k : ℕ)
    (hc : g^k*s = s) : orbitMask g (g*s) k = orbitMask g s k := by
  cases k with
  | zero => simp [orbitMask]
  | succ k =>
    rw [orbit_append]
    rw [pow_succ, mul_assoc] at hc
    rw [hc,Nat.or_comm]
    rfl

private theorem move_bits {n : ℕ} [NeZero n] (g h : Fin n) (gh : g*h=1)
    (s i : Fin n) (k : ℕ) :
    (orbitMask g (g*s) k).testBit (g*i).val = (orbitMask g s k).testBit i.val := by
  have inj : Function.Injective (fun x : Fin n => g*x) := by
    intro x y hxy
    have E := congrArg (fun t : Fin n => h*t) hxy
    simpa only [← mul_assoc, mul_comm h g, gh, one_mul] using E
  induction k generalizing s with
  | zero => simp [orbitMask]
  | succ k ih =>
    simp only [orbitMask,Nat.testBit_or,Nat.testBit_two_pow]
    rw [ih]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Fin.val_inj]
    exact ⟨fun hh => inj hh,congrArg (fun x : Fin n => g*x)⟩

/-- The low bit selects the first orbit, and each successive bit selects the next. -/
def fromOrbits {n : ℕ} (g : Fin n) : List (Fin n × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (s,k)::rest, code =>
      (if code % 2 = 1 then orbitMask g s k else 0) ||| fromOrbits g rest (code/2)

theorem fromOrbits_fixed {n : ℕ} [NeZero n] (g h : Fin n) (gh : g*h=1)
    (l : List (Fin n × ℕ)) (cycles : ∀ p ∈ l, g^p.2*p.1 = p.1) (code : ℕ) (i : Fin n) :
    (fromOrbits g l code).testBit (g*i).val = (fromOrbits g l code).testBit i.val := by
  induction l generalizing code with
  | nil => simp [fromOrbits]
  | cons p l ih =>
    rcases p with ⟨s,k⟩
    simp only [fromOrbits, Nat.testBit_or]
    rw [ih (fun p hp => cycles p (List.mem_cons_of_mem _ hp))]
    by_cases e : code % 2 = 1
    · simp only [if_pos e]
      rw [← orbit_closed g s k (cycles _ List.mem_cons_self), move_bits g h gh, orbit_closed]
      exact cycles _ List.mem_cons_self
    · simp [e]

/-- Decode a four-word certificate over the integers and apply the modular construction. -/
theorem hasMH_of_orbits {n : ℕ} [NeZero n] (m : ℕ) (g h : Fin n)
    (l : List (Fin n × ℕ)) (a b c d : ℕ) (gh : g*h=1)
    (cycles : ∀ p ∈ l, g^p.2*p.1 = p.1) (coverage : covered g l = 2^n-1)
    (scores : ∀ p ∈ l, fourScore n (fromOrbits g l a) (fromOrbits g l b)
      (fromOrbits g l c) (fromOrbits g l d) p.1.val % m = 0) : HasMH m (4*n) := by
  apply HadamardMaskCheck.of_masks (fromOrbits g l a) (fromOrbits g l b)
    (fromOrbits g l c) (fromOrbits g l d)
  apply four_autocorr_of_cover _ _ _ _ _ g h l 0 gh _ coverage
  · intro p hp
    simpa using scores p hp
  · intro i
    exact ⟨fromOrbits_fixed g h gh l cycles a i, fromOrbits_fixed g h gh l cycles b i,
      fromOrbits_fixed g h gh l cycles c i, fromOrbits_fixed g h gh l cycles d i⟩

#print axioms hasMH_of_orbits

end HadamardMaskOrbit
