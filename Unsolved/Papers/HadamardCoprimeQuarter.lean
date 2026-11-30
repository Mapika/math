import Unsolved.Papers.HadamardOddCompositeSquares
import Unsolved.Papers.HadamardTensorScale
import Unsolved.Papers.HadamardPaleyUnitSeed

/-!
STATUS: PARTIAL

# Coprime quarter-orders modulo four times any odd integer

Use a projective increment at the full target modulus. An ordinary Paley
factor puts the quotient order into a unit-square class of the odd modulus;
the two-generator theorem reaches every sufficiently large quarter-order in
each chosen class. See the corresponding proof in
`search/Wiki2/hadamard_prime_asymptotic.md`.
-/

namespace HadamardCoprimeQuarter
open HadamardModular

private theorem scale_down {m b i : ℕ} (O : HasMH 0 (4*b)) (H : HasMH m i) :
    HasMH (4*m) (4*(b*i)) := by
  obtain ⟨M,hs,hg⟩ := (hasMH_iff_integer _ _).mp (tensor_scale O H)
  have hd : (4*m : ℕ) ∣ 4*b*m := ⟨b, by ring⟩
  have hit : HasMH (4*m) ((4*b)*i) := (hasMH_iff_integer _ _).mpr
    ⟨M,hs,fun x y => (hg x y).of_dvd (by exact_mod_cast hd)⟩
  simpa [Nat.mul_assoc] using hit

private theorem grow {m r t seed : ℕ}
    (ht : m ∣ t) (hs : seed ≡ r [MOD m]) (H : HasMH (4*m) (4*seed))
    (step : ∀ n : ℕ, n ≡ 4*r [MOD 4*m] → HasMH (4*m) n → HasMH (4*m) (n+4*t)) :
    ∀ j : ℕ, HasMH (4*m) (4*(seed+t*j)) := by
  intro j
  induction j with
  | zero => simpa using H
  | succ j ih =>
    have hzero : t*j ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (ht.trans (dvd_mul_right t j))
    have hr : seed+t*j ≡ r [MOD m] := by simpa using hs.add hzero
    have h := step _ (hr.mul_left' 4) ih
    convert h using 1
    ring

/-- Assembly for a fixed class from an ordinary seed coprime to the
quarter increment and in the required square class. -/
theorem class_of_seed {m r t b : ℕ} (hm : Odd m) (ht : m ∣ t)
    (hbt : b.Coprime t) (O : HasMH 0 (4*b)) (a s : (ZMod m)ˣ)
    (hr : (r : ZMod m)=a) (hb : (b : ZMod m)=(a:ZMod m)*(s:ZMod m)^2)
    (step : ∀ n : ℕ, n ≡ 4*r [MOD 4*m] → HasMH (4*m) n → HasMH (4*m) (n+4*t)) :
    ∃ B : ℕ, ∀ k : ℕ, B≤k → k ≡ r [MOD m] → HasMH (4*m) (4*k) := by
  obtain ⟨T,hT⟩ := HadamardOddCompositeSquares.eventually_unit_squares hm
  refine ⟨b*T+(b-1)*(t-1), ?_⟩
  intro k hk hkr
  obtain ⟨i,j,hij⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le b t (k-b*T)
    (by simp [hbt.gcd_eq_one]) (by simp only [Nat.pred_eq_sub_one]; omega)
  have hsum : b*(T+i)+t*j=k := by
    have hs : b*i+t*j=k-b*T := by simpa only [mul_comm i b,mul_comm j t] using hij
    rw [Nat.mul_add]; omega
  have hzero : t*j ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (ht.trans (dvd_mul_right t j))
  have hres : b*(T+i) ≡ r [MOD m] := by
    have same : b*(T+i)+t*j ≡ b*(T+i)+0 [MOD m] := Nat.ModEq.rfl.add hzero
    simpa only [hsum,Nat.add_zero] using (same.symm.trans (hsum ▸ hkr))
  have hbase : (b:ZMod m)*(↑(T+i):ZMod m)=a := by
    simpa only [Nat.cast_mul] using ((ZMod.natCast_eq_natCast_iff ..).mpr hres).trans hr
  have hi : (↑(T+i):ZMod m) = ↑(s⁻¹ ^ 2) := by
    apply (a.isUnit.mul (s.isUnit.pow 2)).mul_left_cancel
    rw [← hb, hbase, hb, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul]
    simp [mul_assoc, inv_pow]
  have H : HasMH m (T+i) := hT _ (by omega)
      (hi ▸ (s⁻¹^2).isUnit) (hi ▸ ⟨(↑s⁻¹:ZMod m), by simp [pow_two]⟩)
  exact hsum ▸ grow ht hres (scale_down O H) step j

/-- All sufficiently large coprime quarter-orders at four times any odd modulus. -/
theorem eventually_coprime_quarter {m : ℕ} (hm : Odd m) :
    ∃ B : ℕ, ∀ k : ℕ, B≤k → k.Coprime m → HasMH (4*m) (4*k) := by
  classical
  have hmpos : 0<m := by obtain ⟨j,hj⟩ := hm; omega
  obtain ⟨B,hB⟩ := HadamardSemigroup.finite_class_threshold
    (P:=fun k => HasMH (4*m) (4*k)) hmpos (fun r => r.val.Coprime m) (by
      intro r hr
      obtain ⟨D,hDpos,⟨t,ht⟩,step⟩ := HadamardOddCompositeSquares.coprime_quarter_step hm hr
      have hdpos : 0<m*t := by
        rw [ht, Nat.mul_assoc] at hDpos
        exact Nat.pos_of_mul_pos_left hDpos
      let hu := (ZMod.isUnit_iff_coprime r.val m).mpr hr
      obtain ⟨b,_,hbt,O,s,hbs⟩ := HadamardPaleyUnitSeed.ordinary_for_class hm hdpos hu.unit
      apply class_of_seed hm (dvd_mul_right m t) hbt O hu.unit s hu.unit_spec.symm hbs
      intro n hn H
      simpa only [ht,Nat.mul_assoc] using step n hn H)
  refine ⟨B,fun k hk hu => hB k hk ?_⟩
  change (k % m).Coprime m
  apply (ZMod.isUnit_iff_coprime _ _).mp
  simpa using (ZMod.isUnit_iff_coprime k m).mpr hu

/-- The integer sign-matrix statement, with the full Gram congruence. -/
theorem integer_matrix {m : ℕ} (hm : Odd m) :
    ∃ B : ℕ, ∀ k : ℕ, B≤k → k.Coprime m →
      ∃ H : Matrix (Fin (4*k)) (Fin (4*k)) ℤ,
        (∀ i j, H i j=1 ∨ H i j= -1) ∧
        ∀ i j, (H*H.transpose) i j ≡ (if i=j then (4*k:ℤ) else 0) [ZMOD (4*m:ℤ)] := by
  obtain ⟨B,hB⟩ := eventually_coprime_quarter hm
  refine ⟨B, fun k hk hc => ?_⟩
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    (hasMH_iff_integer (4*m) (4*k)).mp (hB k hk hc)

#print axioms class_of_seed
#print axioms eventually_coprime_quarter
#print axioms integer_matrix

end HadamardCoprimeQuarter
