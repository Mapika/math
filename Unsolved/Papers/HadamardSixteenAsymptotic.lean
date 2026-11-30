import Unsolved.Papers.HadamardSixteenSeeds

/-!
STATUS: PARTIAL

# All sufficiently large sixteen-divisible orders at every fixed positive modulus

The marked submatrix argument at a general modulus uses an odd quarter-order
for its Paley minor. Sixteenth-orders in each finer class can then be reached
by iterating one fixed two-character expansion.
-/
namespace HadamardSixteenAsymptotic
open HadamardModular HadamardMinorExtension

/-- The parameter and finite-progression argument applies to any system
of starting matrices with the prescribed sign block. -/
theorem of_marked_seeds {M : ℕ} (hm : 0<M)
    (seeds : ∀ {s D : ℕ}, 0<D → ∀ (C : Matrix (Fin s) (Fin s) ℤ),
      (∀ i j,C i j=1 ∨ C i j= -1) → ∀ r : ℕ, ∃ k : ℕ, k≡r [MOD D] ∧ Marked M (16*k) C) :
    ∃ B : ℕ, ∀ k : ℕ, B≤k → HasMH M (16*k) := by
  suffices classes : ∀ r : Fin M, True → ∃ B : ℕ, ∀ k : ℕ, B≤k → k≡r.val [MOD M] → HasMH M (16*k) by
    obtain ⟨B,hB⟩ := HadamardSemigroup.finite_class_threshold hm (fun _ => True) classes
    exact ⟨B,fun k hk => hB k hk trivial⟩
  intro r _
  obtain ⟨a,p,q,ha,HC,hp,hq,hp4,hq4,hpq,prod,res⟩ := HadamardSixteenParameters.choose hm r.val
  obtain ⟨C,hC,hGram⟩ := (hasMH_iff_integer ..).mp HC
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have gram (i j : Fin (4*a)) : ∑ t,C i t*C j t=if i=j then (4*a:ℤ) else 0 := by
    simpa [Matrix.mul_apply] using hGram i j
  obtain ⟨b,eqb⟩ := Nat.modEq_iff_dvd' (by omega : 1≤p*q) |>.mp prod.symm
  have hb : 0<b := by
    by_contra! z
    have : b=0 := by omega
    rw [this,Nat.mul_zero] at eqb
    omega
  let D := a*(M*b)
  have pos : 0<D := Nat.mul_pos ha (Nat.mul_pos hm hb)
  have md : M∣D := dvd_mul_of_dvd_right (dvd_mul_right M b) a
  have expansion (k : ℕ) (hk : k≡r.val [MOD M]) (H : Marked M (16*k) C) :
      Marked M (16*(k+D)) C := by
    have hr := (hk.mul_left 4).trans (res.of_mul_left 4)
    have sz : 16*k≡(4*a)*(1+q) [MOD M] := by
      have e := hr.mul_left 4
      convert e using 1 <;> ring
    have h := prime_step hp4 hq4 (prod.of_mul_left 4) sz gram H
    exact (show 16*(k+D)=16*k+(4*a)*(p*q-1) by rw [eqb]; dsimp [D]; ring) ▸ h
  obtain ⟨N,hN⟩ := HadamardSemigroup.finite_class_threshold (P:=fun k => HasMH M (16*k))
    pos (fun z => z.val≡r.val [MOD M]) (by
      intro z hz
      obtain ⟨k,hk,H⟩ := seeds pos C hC z.val
      have grow (j : ℕ) : Marked M (16*(k+D*j)) C := by
        induction j with
        | zero => simpa using H
        | succ j ih =>
          have step := expansion (k+D*j) (by
            simpa only [Nat.add_zero] using ((hk.of_dvd md).trans hz).add
              ((md.trans (dvd_mul_right D j)).modEq_zero_nat)) ih
          simpa only [Nat.mul_succ,Nat.add_assoc] using step
      refine ⟨k,fun n hn h => ?_⟩
      obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add hn).mp (hk.trans h.symm)
      simpa only [hj,Nat.mul_comm D j] using (grow j).hasMH)
  exact ⟨N,fun n hn hr => hN n hn (((Nat.mod_modEq n D).of_dvd md).trans hr)⟩

/-- Uniform in the order, with a threshold depending on the positive modulus. -/
theorem all_large {M : ℕ} (hm : 0<M) : ∃ B : ℕ, ∀ k : ℕ, B≤k → HasMH M (16*k) :=
  of_marked_seeds hm (by
    intro s D hp C hs r
    obtain ⟨k,_,hr,H⟩ := HadamardSixteenSeeds.arbitrarily_large (M:=M) hp C hs r 0
    exact ⟨k,hr,H⟩)

/-- Every sufficiently large multiple of sixteen has an integer sign matrix
whose entire Gram matrix is congruent to the scalar identity. -/
theorem integer_matrices {M : ℕ} (hm : 0<M) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → 16∣n →
      ∃ H : Matrix (Fin n) (Fin n) ℤ, (∀ i j,H i j=1 ∨ H i j= -1) ∧
        ∀ i j,(H*H.transpose) i j ≡ (if i=j then (n:ℤ) else 0) [ZMOD (M:ℤ)] := by
  obtain ⟨B,hB⟩ := all_large hm
  refine ⟨16*B,fun n hn h => ?_⟩
  obtain ⟨k,rfl⟩ := h
  exact (hasMH_iff_integer ..).mp (hB k (by omega))

#print axioms of_marked_seeds
#print axioms all_large
#print axioms integer_matrices
end HadamardSixteenAsymptotic
