import Unsolved.Papers.HadamardModularExtension
import Unsolved.Papers.HadamardSemigroup
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# All sufficiently large orders congruent to one modulo an odd prime

Two signed regular squares of integral Paley matrices give coprime increments
after division by the modulus. The numerical semigroup starts at order one.
-/

namespace HadamardResidueOne

open HadamardModular

/-- Dirichlet's theorem with two independently prescribed reduced residues. -/
private theorem prime_in_pair {m n a b : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : m.Coprime n) (ha : a.Coprime m) (hb : b.Coprime n) (L : ℕ) :
    ∃ s > L, s.Prime ∧ s ≡ a [MOD m] ∧ s ≡ b [MOD n] := by
  obtain ⟨u, hum, hun⟩ := Nat.chineseRemainder hmn a b
  have hunit : u.Coprime (m*n) := Nat.coprime_mul_iff_right.mpr
    ⟨hum.gcd_eq.trans ha, hun.gcd_eq.trans hb⟩
  obtain ⟨s, hsL, hs, hsu⟩ := Nat.forall_exists_prime_gt_and_modEq L
    (Nat.ne_of_gt (Nat.mul_pos hm hn)) hunit
  exact ⟨s, hsL, hs, ((hsu.of_dvd (dvd_mul_right m n)).trans hum),
    ((hsu.of_dvd (dvd_mul_left n m)).trans hun)⟩

private theorem regular_step {ℓ s a : ℕ} (hℓ : 2 ≤ ℓ) (hs : s.Prime)
    (h4 : s % 4 = 3) (hmod : ℓ ∣ s+2) (hinc : (s+1)^2 = 1+ℓ*a) :
    ∀ n, n ≡ 1 [MOD ℓ] → HasMH ℓ n → HasMH ℓ (n+ℓ*a) := by
  have : Fact s.Prime := ⟨hs⟩
  have hzero : ((s+2 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hmod
  have hcard : (Fintype.card (Option (ZMod s)) : ZMod ℓ) = -1 := by
    simp only [Fintype.card_option, ZMod.card, Nat.cast_add, Nat.cast_one]
    push_cast at hzero
    linear_combination hzero
  intro n hr h
  cases n with
  | zero =>
      simp [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < ℓ by omega)] at hr
  | succ n =>
      have hz := (ZMod.natCast_eq_natCast_iff _ _ ℓ).mpr hr
      have hprev : (n : ZMod ℓ) = 0 := by simpa using hz
      have step := regular_square_step (HadamardRegularSquare.paleyMatrix (ZMod s))
        (HadamardRegularSquare.paleyMatrix_sign _)
        (HadamardRegularSquare.paleyMatrix_gram _
          (by rw [ZMod.ringChar_zmod_n]; omega) (by simpa using h4)) hcard h hprev
      simpa [hinc, Nat.add_assoc] using step

/-- Obtain two coprime increment factors, each realized by a Paley square. -/
private theorem increment_pair {ℓ : ℕ} (hp : ℓ.Prime) (hodd : Odd ℓ) :
    ∃ a b : ℕ, a.Coprime b ∧
      (∀ n, n ≡ 1 [MOD ℓ] → HasMH ℓ n → HasMH ℓ (n+ℓ*a)) ∧
      (∀ n, n ≡ 1 [MOD ℓ] → HasMH ℓ n → HasMH ℓ (n+ℓ*b)) := by
  have hℓ := hp.two_le
  have h2 : Nat.Coprime 2 ℓ := Nat.coprime_two_left.mpr hodd
  have h4 : Nat.Coprime 4 ℓ := h2.pow_left 2
  have hres : (ℓ-2).Coprime ℓ := by
    apply (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    obtain ⟨k, hk⟩ := hodd
    have := Nat.le_of_dvd (show 0 < ℓ-2 by omega) hd
    omega
  obtain ⟨s, hsL, hs, hs4, hsℓ⟩ := prime_in_pair (m:=4) (n:=ℓ^2)
    (a:=3) (b:=ℓ-2) (by decide) (by positivity) (h4.pow_right 2)
    (by decide) (hres.pow_right 2) ℓ
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_exists_eq_add (by omega : ℓ-2 ≤ s)).mp hsℓ.symm
  let a := s * (1+ℓ*j)
  have hsadd : s+2 = ℓ*(1+ℓ*j) := by
    have he : ℓ-2+2 = ℓ := by omega
    nlinarith only [hj, he]
  have hinc : (s+1)^2 = 1+ℓ*a := by dsimp [a]; nlinarith only [congrArg (s*·) hsadd]
  have has : a.Coprime ℓ := by
    apply Nat.coprime_mul_iff_left.mpr
    constructor
    · exact hs.coprime_iff_not_dvd.mpr (fun h => (not_le.mpr hsL) (Nat.le_of_dvd hp.pos h))
    · rw [Nat.coprime_iff_gcd_eq_one]
      simp
  have ha : 0 < a := Nat.mul_pos hs.pos (by omega)
  have h4a : 0 < 4*a := by positivity
  have hpred : 4*a-1+1 = 4*a := by omega
  have hres' : (4*a-1).Coprime (4*a) := by
    nth_rw 2 [← hpred]
    exact Nat.coprime_self_add_right.mpr (by simp)
  obtain ⟨q, hqL, hq, hq4a, hqℓ⟩ := prime_in_pair h4a hp.pos
    (Nat.coprime_mul_iff_left.mpr ⟨h4, has⟩) hres' hres (4*a+ℓ)
  obtain ⟨i, hi⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 4*a-1 ≤ q)).mp hq4a.symm
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_exists_eq_add (by omega : ℓ-2 ≤ q)).mp hqℓ.symm
  have hqadd : q+1 = 4*a*(i+1) := by nlinarith only [hi, hpred]
  have hqmod : q % 4 = 3 := by
    rw [Nat.mul_assoc] at hqadd
    omega
  have hqsum : q+2 = ℓ*(1+u) := by
    have he : ℓ-2+2 = ℓ := by omega
    nlinarith only [hu, he]
  let b := q*(1+u)
  have hinc' : (q+1)^2 = 1+ℓ*b := by dsimp [b]; nlinarith only [congrArg (q*·) hqsum]
  have hdiv : a ∣ (q+1)^2 := by
    apply dvd_pow (show a ∣ q+1 from ⟨4*(i+1), by nlinarith only [hqadd]⟩)
    decide
  rw [hinc'] at hdiv
  have hab : a.Coprime b := by
    apply Nat.Coprime.of_dvd hdiv (dvd_mul_left b ℓ)
    simp
  exact ⟨a, b, hab, regular_step hℓ hs hs4 ⟨_, hsadd⟩ hinc,
    regular_step hℓ hq hqmod ⟨_, hqsum⟩ hinc'⟩

/-- For each fixed odd prime, the entire residue-one class is admissible
above a threshold depending only on the modulus. -/
theorem eventually_one {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : Odd ℓ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ≡ 1 [MOD ℓ] → HasMH ℓ n := by
  have hp : ℓ.Prime := Fact.out
  obtain ⟨a,b,hab,ha,hb⟩ := increment_pair hp hℓ
  have hseed : HasMH ℓ 1 := by
    refine ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, ?_⟩
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  exact ⟨_, HadamardSemigroup.coprime_steps hp.pos hab (Nat.ModEq.refl 1) hseed ha hb⟩

#print axioms eventually_one

end HadamardResidueOne
