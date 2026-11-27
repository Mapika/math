import Unsolved.Papers.HadamardJoinedArrays
import Unsolved.Papers.HadamardMaskOrbit

/-!
# Packed cyclic certificates for the modulus-128 construction

Four masks describe the negative positions of each side of a pair of
Goethals–Seidel arrays. The signed row sums and the sixteen rectangular
cross terms are computed from these masks. The groups may have different
orders. The modulus-128 witnesses are listed in the accompanying replay.
-/

namespace HadamardJoinedMasks
open HadamardModular HadamardGoethalsSeidel HadamardMaskCheck HadamardJoinedArrays
open scoped BigOperators

def signs {n : ℕ} (a : Fin 4 → ℕ) (k : Fin 4) : Fin n → ZMod 128 := maskWord (a k)

theorem isSign {n : ℕ} (a : Fin 4 → ℕ) (k : Fin 4) : IsSign (signs (n:=n) a k) := by
  intro t; unfold signs maskWord; split <;> simp

/-- Four periodic inner products at each nonzero shift. -/
def valid (n v : ℕ) [NeZero n] (a : Fin 4 → ℕ) : Prop :=
  ∀ s : Fin n, s ≠ 0 →
    ((∑ k, autocorr n (a k) s) + 4*v) % 128 = 0

instance (n v : ℕ) [NeZero n] (a : Fin 4 → ℕ) : Decidable (valid n v a) :=
  inferInstanceAs (Decidable (∀ s : Fin n, s ≠ 0 → _))

/-- A multiplier orbit cover verifies all shifts on one side of the join. -/
theorem valid_of_cover (n v : ℕ) [NeZero n] (a : Fin 4 → ℕ) (g h : Fin n)
    (orbits : List (Fin n × ℕ)) (hu : g*h = 1)
    (hw : ∀ i : Fin n, (a 0).testBit (g*i).val = (a 0).testBit i.val ∧
      (a 1).testBit (g*i).val = (a 1).testBit i.val ∧
      (a 2).testBit (g*i).val = (a 2).testBit i.val ∧
      (a 3).testBit (g*i).val = (a 3).testBit i.val)
    (hc : HadamardMaskOrbit.covered g orbits = 2^n-1)
    (ht : ∀ t ∈ orbits, HadamardMaskOrbit.fourScore n (a 0) (a 1) (a 2) (a 3) t.1.val % 128 =
      (-(4*(v : ℤ))) % 128) : valid n v a := by
  intro s hs
  have hoff := HadamardMaskOrbit.four_autocorr_of_cover 128 _ _ _ _ g h orbits _ hu hw hc ht s hs
  simp only [Fin.sum_univ_four]
  omega

theorem comp {n v : ℕ} [NeZero n] (a : Fin 4 → ℕ) (h : valid n v a) :
    compensates (signs (n:=n) a) v := by
  intro s hs
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 128).mpr (Int.dvd_of_emod_eq_zero (h s hs))
  simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast, Int.cast_sum] at hh
  simp only [signs,corr_eq_score]
  simpa only [autocorr,neg_mul] using eq_neg_of_add_eq_zero_left hh

/-- The connector sends a vector of four ones to the block row signs. -/
def connector : Matrix (Fin 4) (Fin 4) (ZMod 128) := rowTotals (fun _ => 1)

private theorem connector_ok : IsMH connector := by
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · decide +kernel

def totals (n : ℕ) (a : Fin 4 → ℕ) : Matrix (Fin 4) (Fin 4) (ZMod 128) :=
  rowTotals (fun k => (score n (a k) 0 : ZMod 128))

theorem sums_eq (n : ℕ) (a : Fin 4 → ℕ) (k : Fin 4) :
    (∑ t : Fin n, signs a k t) = (score n (a k) 0 : ZMod 128) := by
  simpa [signs,maskWord] using dot_eq_score 128 n (a k) 0

/-- The finite cross-block check depends only on eight signed row sums. -/
def compatible (u v : ℕ) (a b : Fin 4 → ℕ) : Prop :=
  ∀ i j, (∑ k, totals u a i k * connector j k) + (∑ k, connector i k * totals v b j k) = 0

instance (u v : ℕ) (a b : Fin 4 → ℕ) : Decidable (compatible u v a b) :=
  inferInstanceAs (Decidable (∀ _i _j : Fin 4, _))

theorem construct {u v : ℕ} [NeZero u] [NeZero v] (a b : Fin 4 → ℕ)
    (ha : valid u v a) (hb : valid v u b) (hc : compatible u v a b) :
    HasMH 128 (4*(u+v)) := by
  have h := HadamardJoinedArrays.construct (signs (n:=u) a) (signs (n:=v) b)
    (isSign a) (isSign b) (by simpa using comp a ha) (by simpa using comp b hb)
    connector connector_ok (by simpa only [compatible,totals,sums_eq] using hc)
  simpa using h

/-- Join any finite abelian group's four sequences to a packed cyclic side. -/
theorem construct_with_right_cyclic {G : Type*} [Fintype G] [AddCommGroup G]
    {u v : ℕ} [NeZero v] (f : Fin 4 → G → ZMod 128) (b : Fin 4 → ℕ)
    (rowSums : Fin 4 → ZMod 128) (hu : Fintype.card G = u)
    (hsign : ∀ k, IsSign (f k)) (hf : compensates f v) (hb : valid v u b)
    (hsums : ∀ k, ∑ x, f k x = rowSums k)
    (hc : ∀ i j, (∑ k, rowTotals rowSums i k * connector j k) +
      (∑ k, connector i k * totals v b j k) = 0) : HasMH 128 (4*(u+v)) := by
  have h := HadamardJoinedArrays.construct f (signs (n:=v) b) hsign (isSign b)
    (by simpa using hf) (by simpa only [hu] using comp b hb)
    connector connector_ok (by simpa only [hsums, totals, sums_eq] using hc)
  simpa only [hu, Fintype.card_fin] using h

#print axioms construct

end HadamardJoinedMasks
