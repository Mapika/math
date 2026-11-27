import Unsolved.Papers.HadamardOddPartParameters
import Unsolved.Papers.HadamardMarkedSeeds
import Unsolved.Papers.HadamardMod128

/-!
# The asymptotic modular Hadamard conjecture for every odd part

For every fixed odd m, all sufficiently large multiples of four are
orders of integer sign matrices orthogonal modulo 4m. In each residue
class replace a marked ordinary Hadamard minor by a character block.
The replacement retains a copy of the minor for the next iteration.
-/
namespace HadamardOddPartAsymptotic
open HadamardMinorExtension HadamardModular

private theorem class_tail {m : ℕ} (hm : Odd m) (r : ℕ) :
    ∃ N : ℕ, ∀ k : ℕ, N≤k → k≡r [MOD m] → HasMH (4*m) (4*k) := by
  obtain ⟨a,p,q,ha,HC,hp,hq,hp4,hq4,hpq,hmod,hres⟩ := HadamardOddPartParameters.choose hm r
  obtain ⟨C,hC,hGram⟩ := (hasMH_iff_integer ..).mp HC
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have gram (i j : Fin (4*a)) : ∑ z, C i z*C j z = if i=j then (4*a:ℤ) else 0 := by
    simpa [Matrix.mul_apply] using hGram i j
  let D := a*(p*q-1)
  have dpos : 0<D := Nat.mul_pos ha (by omega)
  have md : m∣D := by
    have d := (Nat.modEq_iff_dvd' (show 1≤p*q by omega)).mp hmod.symm
    exact dvd_mul_of_dvd_right ((dvd_mul_left m 4).trans d) a
  have step (k : ℕ) (hk : k≡r [MOD m]) (H : Marked (4*m) (4*k) C) :
      Marked (4*m) (4*(k+D)) C := by
    have res := (hk.trans hres).mul_left' 4
    have res' : 4*k≡(4*a)*(1+q) [MOD 4*m] := by simpa only [Nat.mul_assoc] using res
    have out := prime_step hp4 hq4 hmod res' gram H
    exact (show 4*(k+D) = 4*k+(4*a)*(p*q-1) by dsimp [D]; ring) ▸ out
  obtain ⟨N,hN⟩ := HadamardSemigroup.finite_class_threshold (P:=fun k => HasMH (4*m) (4*k))
    dpos (fun z => z.val≡r [MOD m]) (by
      intro z hz
      obtain ⟨k,_,hk,H⟩ := HadamardMarkedSeeds.arbitrarily_large hm dpos C hC z.val 0
      have grow (j : ℕ) : Marked (4*m) (4*(k+D*j)) C := by
        induction j with
        | zero => simpa using H
        | succ j ih =>
          have d0 := (md.trans (dvd_mul_right D j)).modEq_zero_nat
          have hr : k+D*j≡r [MOD m] := by simpa using ((hk.of_dvd md).trans hz).add d0
          simpa only [Nat.mul_succ,Nat.add_assoc] using step _ hr ih
      refine ⟨k,fun n hn hz' => ?_⟩
      obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add hn).mp (hk.trans hz'.symm)
      simpa only [hj,Nat.mul_comm D j] using (grow j).hasMH)
  exact ⟨N,fun k hk hr => hN k hk (((Nat.mod_modEq k D).of_dvd md).trans hr)⟩

/-- A single threshold for all quarter-orders once the odd modulus is fixed. -/
theorem all_large {m : ℕ} (hm : Odd m) :
    ∃ B : ℕ, ∀ k : ℕ, B≤k → HasMH (4*m) (4*k) := by
  have mp : 0<m := by obtain ⟨t,ht⟩ := hm; omega
  obtain ⟨B,hB⟩ := HadamardSemigroup.finite_class_threshold mp (fun _ => True)
    (P:=fun k => HasMH (4*m) (4*k)) (fun z _ => class_tail hm z.val)
  exact ⟨B,fun k hk => hB k hk trivial⟩

/-- The full eventual spectrum at four times any odd positive integer. -/
theorem spectrum {m : ℕ} (hm : Odd m) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → (HasMH (4*m) n ↔ 4∣n) := by
  obtain ⟨B,hB⟩ := all_large hm
  refine ⟨4*(B+1),fun n hn => ⟨HadamardMod128.four_dvd_of_three_rows (dvd_mul_right 4 m) (by omega),?_⟩⟩
  rintro ⟨k,rfl⟩
  exact hB k (by omega)

/-- Integer signs and congruences of the entire Gram matrix. -/
theorem integer_matrices {m : ℕ} (hm : Odd m) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n →
      ((∃ H : Matrix (Fin n) (Fin n) ℤ, (∀ i j, H i j=1 ∨ H i j= -1) ∧
        ∀ i j, (H*H.transpose) i j ≡ (if i=j then (n:ℤ) else 0) [ZMOD (4*m:ℤ)]) ↔ 4∣n) := by
  obtain ⟨N,hN⟩ := spectrum hm
  refine ⟨N,fun n hn => ?_⟩
  simpa only [hasMH_iff_integer,Nat.cast_mul,Nat.cast_ofNat] using hN n hn

#print axioms spectrum
#print axioms integer_matrices
end HadamardOddPartAsymptotic
