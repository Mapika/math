import Unsolved.Papers.HadamardProjectiveDesign

/-!
STATUS: PARTIAL

# Parameters and finite geometry for the Wilson–Brouwer construction
-/

namespace HadamardWilsonBrouwer
open HadamardProjectiveDesign
open scoped HadamardProjectiveDesign BigOperators

/-- The numerical incidence conclusion of Brouwer's symmetric design.
Writing the doubled pair count gives an integer equality for odd q. -/
def Incidence (q d : ℕ) : Prop :=
  let v := 1+2*q*pointsOfRank q d
  ∃ A : Matrix (Fin v) (Fin v) ℤ, (∀ i j,A i j=0 ∨ A i j=1) ∧
    (∀ i, ∑ t,A i t=(q:ℤ)^d) ∧
    ∀ i j,i≠j → 2*(∑ t,A i t*A j t)=(q:ℤ)^(d-1)*(q-1)

abbrev Vec (q s : ℕ) := Fin ((s+1)+1) → ZMod q
abbrev Dirs (q s : ℕ) [Fact q.Prime] := Points (ZMod q) (s+1)

/-- The level sets of one or two independent linear forms and the signed
projective weighing matrix used in Brouwer's symmetric design. -/
structure Geometry (q s : ℕ) [Fact q.Prime] where
  level : Dirs q s → Vec q s → ZMod q
  coeff : Dirs q s → Dirs q s → ℤ
  vals : ∀ i t, coeff i t = 0 ∨ coeff i t = 1 ∨ coeff i t = -1
  single : ∀ (i) (f : ZMod q → ℤ),
    ∑ x, f (level i x) = (q:ℤ)^(s+1) * ∑ a, f a
  pair : ∀ i j, i ≠ j → ∀ (f g : ZMod q → ℤ),
    ∑ x, f (level i x) * g (level j x) = (q:ℤ)^s * (∑ a, f a) * ∑ b, g b
  zeros : ∀ i, ∑ t, (if coeff i t=0 then (1:ℤ) else 0) = pointsOfRank q (s+1)
  bothZeros : ∀ i j, i ≠ j →
    ∑ t, (if coeff i t=0 ∧ coeff j t=0 then (1:ℤ) else 0) = pointsOfRank q s
  orth : ∀ i j, i ≠ j → ∑ t, coeff i t * coeff j t = 0

end HadamardWilsonBrouwer
