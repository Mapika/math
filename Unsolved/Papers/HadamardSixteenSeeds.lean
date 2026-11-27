import Unsolved.Papers.HadamardSixteenParameters
import Unsolved.Papers.HadamardFixedPattern
import Unsolved.Papers.HadamardMinorExtension

/-!
# Ordinary Hadamard matrices in every progression of sixteenth-orders

Two ordinary Paley factors give arbitrarily large orders `16*k` in every
class of `k` modulo every positive period. The larger factor can itself be
required to exceed any prescribed bound. The fixed-pattern theorem then
places any given sign matrix inside the resulting ordinary matrix.
-/
namespace HadamardSixteenSeeds

open HadamardModular HadamardMinorExtension

/-- Two ordinary factors, with no coprimality assumption on the residue.
The first has order one more than a prime three modulo four. -/
theorem two_factors {D : ℕ} (hD : 0 < D) (r bound : ℕ) :
    ∃ b a : ℕ, bound < b ∧ 0 < a ∧ b*a ≡ r [MOD D] ∧
      (4*b-1).Prime ∧ HasMH 0 (4*b) ∧ HasMH 0 (4*a) := by
  obtain ⟨a,p,q,ha,HA,_,_,_,hq4,_,hpq,hr⟩ := HadamardSixteenParameters.choose hD r
  have hprod : (p*q).Coprime (4*D) := hpq.gcd_eq.trans (by simp)
  obtain ⟨t,ht,htp,htq⟩ := Nat.forall_exists_prime_gt_and_modEq (4*bound+4)
    (by positivity : 4*D ≠ 0) ((Nat.coprime_mul_iff_left.mp hprod).2)
  have ht4 : t%4=3 := (show t%4=q%4 from htq.of_mul_right D).trans hq4
  let b := (1+t)/4
  have four : 1+t=4*b := by dsimp [b]; omega
  have eq : 4*r ≡ 4*(b*a) [MOD 4*D] := by
    calc
      4*r ≡ a*(1+q) [MOD 4*D] := hr
      _ ≡ a*(1+t) [MOD 4*D] := ((htq.symm).add_left 1).mul_left a
      _ = 4*(b*a) := by rw [four]; ring
  have P : Fact t.Prime := ⟨htp⟩
  have HB : HasMH 0 (4*b) := by simpa only [← four, Nat.add_comm 1 t] using paley (m:=0) t ht4
  exact ⟨b,a,by omega,ha,(eq.mul_left_cancel' (by decide : 4≠0)).symm,
    by rwa [show 4*b-1=t by omega],HB,HA⟩

/-- An ordinary integer sign matrix, with an exact Gram identity and a specified minor. -/
theorem integer {D s : ℕ} (hD : 0<D)
    (C : Matrix (Fin s) (Fin s) ℤ) (hC : ∀ i j, C i j = 1 ∨ C i j = -1)
    (r bound : ℕ) :
    ∃ k : ℕ, bound<k ∧ k ≡ r [MOD D] ∧
      ∃ H : Matrix (Fin (16*k)) (Fin (16*k)) ℤ,
        (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H*H.transpose=(16*k:ℕ) • (1:Matrix _ _ ℤ) ∧
        ∃ row col : Fin s ↪ Fin (16*k), ∀ i j, H (row i) (col j)=C i j := by
  obtain ⟨b,a,hb,ha,hr,_,HB,HA⟩ := two_factors hD r (bound+HadamardFixedPattern.threshold s)
  have le : b≤b*a := Nat.le_mul_of_pos_right b ha
  have Hord : HasMH 0 (16*(b*a)) := by
    convert tensor HB HA using 1
    ring
  obtain ⟨H,S,G⟩ := (hasMH_iff_integer ..).mp Hord
  have gram : H*H.transpose=((16*(b*a):ℕ):ℤ) • (1:Matrix _ _ ℤ) := by
    ext i j
    simpa [Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] using G i j
  obtain ⟨row,col,minor⟩ := HadamardFixedPattern.embeds_of_row_gram H C S hC gram (by omega)
  exact ⟨b*a,by omega,hr,H,S,by simpa using gram,row,col,minor⟩

/-- The same ordinary witness, reduced to any requested modulus. -/
theorem arbitrarily_large {M D s : ℕ} (hD : 0<D)
    (C : Matrix (Fin s) (Fin s) ℤ) (hC : ∀ i j, C i j = 1 ∨ C i j = -1)
    (r bound : ℕ) : ∃ k, bound<k ∧ k ≡ r [MOD D] ∧ Marked M (16*k) C := by
  obtain ⟨k,large,hr,H,sign,gram,row,col,minor⟩ := integer hD C hC r bound
  refine ⟨k,large,hr,(fun i j => (H i j : ZMod M)),⟨?_,?_⟩,row,col,?_⟩
  · intro i j
    rcases sign i j with h|h
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h])
  · intro i j hij
    have h := congrArg (fun T : Matrix _ _ ℤ => T i j) gram
    have hz : ∑ t, H i t * H j t = 0 := by simpa [Matrix.mul_apply,Matrix.one_apply,hij] using h
    simpa using congrArg (Int.castRingHom (ZMod M)) hz
  · intro i j
    exact congrArg (Int.castRingHom (ZMod M)) (minor i j)

#print axioms two_factors
#print axioms integer
#print axioms arbitrarily_large
end HadamardSixteenSeeds
