import Unsolved.Papers.HadamardPrimitiveIncrement
import Unsolved.Papers.HadamardMarkedSeeds
import Unsolved.Papers.HadamardSquareProgressionSeed
import Unsolved.Papers.HadamardSingularDet

/-!
# The eventual odd-order spectrum for every fixed odd modulus

Every square class, including a singular class whose predecessor is a
nonunit, admits modular Hadamard matrices at every sufficiently large order.
At odd orders the integral Gram determinant supplies the converse.
-/
namespace HadamardCompositeOddSpectrum
open HadamardModular HadamardMinorExtension

/-- Iterate a fixed minor expansion. The modulus of the order class e
can be any multiple of the matrix modulus dividing the increment D. -/
theorem tail_of_increment {m D e s p q r : ℕ} (hm : Odd m) (dpos : 0<D)
    (me : m∣e) (ed : e∣D) (H : HasMH 0 s) (hp : p.Prime) (hq : q.Prime)
    (p4 : p%4=3) (q4 : q%4=3) (prod : p*q≡1 [MOD m])
    (res : r≡s*(1+q) [MOD m]) (eq : s*(p*q-1)=D)
    (seed : ∀ z : ℕ, z≡r [MOD e] → ∃ k : ℕ, 0<k ∧ k≡z [MOD D] ∧ HasMH m k) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → n≡r [MOD e] → HasMH m n := by
  obtain ⟨C,sign,gram⟩ := (hasMH_iff_integer ..).mp H
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have dot (i j : Fin s) : ∑ t,C i t*C j t=if i=j then (s:ℤ) else 0 := by
    simpa [Matrix.mul_apply] using gram i j
  obtain ⟨N,hN⟩ := HadamardSemigroup.finite_class_threshold (P:=HasMH m) dpos
    (fun z => z.val≡r [MOD e]) (by
      intro z hz
      obtain ⟨k,hk,hkz,H⟩ := seed z.val hz
      obtain ⟨u,_,hu,mark⟩ := HadamardMarkedSeeds.mark_scaled (d:=1) hm dpos
        (by simpa using hk : 0<1*k) C sign (by simpa using H)
      simp only [one_mul] at mark
      have uz := hu.trans hkz
      have grow (j : ℕ) : Marked m (u+D*j) C := by
        induction j with
        | zero => simpa using mark
        | succ j ih =>
          have d0 := (ed.trans (dvd_mul_right D j)).modEq_zero_nat
          have hr : u+D*j≡r [MOD e] := by simpa using ((uz.of_dvd ed).trans hz).add d0
          simpa only [eq,Nat.mul_succ,Nat.add_assoc] using prime_step p4 q4 prod ((hr.of_dvd me).trans res) dot ih
      refine ⟨u,fun n hn hnz => ?_⟩
      obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add hn).mp (uz.trans hnz.symm)
      simpa only [hj,Nat.mul_comm D j] using (grow j).hasMH)
  exact ⟨N,fun n hn hr => hN n hn (((Nat.mod_modEq n D).of_dvd ed).trans hr)⟩

/-- A fixed residue can be propagated if initial matrices occur in each
finer progression with complementary modulus coprime to m. -/
theorem class_tail {m : ℕ} (hm : Odd m) (r : ℕ)
    (seed : ∀ L : ℕ, 0<L → m.Coprime L → ∀ z : ℕ, z≡r [MOD m] →
      ∃ k : ℕ, 0<k ∧ k≡z [MOD m*L] ∧ HasMH m k) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → n≡r [MOD m] → HasMH m n := by
  obtain ⟨s,p,q,L,H,hp,hq,p4,q4,prod,res,hL,cop,eq⟩ := HadamardPrimitiveIncrement.choose hm r
  have mp : 0<m := by obtain ⟨v,hv⟩ := hm; omega
  exact tail_of_increment hm (Nat.mul_pos mp hL) (dvd_refl m) (dvd_mul_right m L)
    H hp hq p4 q4 prod res eq (seed L hL cop)

/-- All square classes occur at every sufficiently large order. -/
theorem eventually_squares {m : ℕ} (hm : Odd m) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → IsSquare (n:ZMod m) → HasMH m n := by
  have mp : 0<m := by obtain ⟨v,hv⟩ := hm; omega
  obtain ⟨N,hN⟩ := HadamardSemigroup.finite_class_threshold (P:=HasMH m) mp
    (fun z => IsSquare (z.val:ZMod m)) (by
      intro z hz
      apply class_tail hm z.val
      intro L hL cop w hw
      exact HadamardSquareProgressionSeed.seed hm hL cop
        (((ZMod.natCast_eq_natCast_iff ..).mpr hw).symm ▸ hz))
  exact ⟨N,fun n hn hs => hN n hn (by simpa using hs)⟩

/-- At odd orders the square criterion is necessary and eventually sufficient. -/
theorem spectrum {m : ℕ} (hm : Odd m) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → Odd n → (HasMH m n ↔ IsSquare (n:ZMod m)) := by
  obtain ⟨N,hN⟩ := eventually_squares hm
  exact ⟨N,fun n hn ho => ⟨HadamardSingularDet.square_of_odd_modulus hm ho,hN n hn⟩⟩

theorem integer_matrices {m : ℕ} (hm : Odd m) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → Odd n →
      ((∃ A : Matrix (Fin n) (Fin n) ℤ, (∀ i j,A i j=1 ∨ A i j= -1) ∧
        ∀ i j,(A*A.transpose) i j ≡ (if i=j then (n:ℤ) else 0) [ZMOD m]) ↔
        IsSquare (n:ZMod m)) := by
  simpa only [hasMH_iff_integer] using spectrum hm

#print axioms class_tail
#print axioms eventually_squares
#print axioms spectrum
#print axioms integer_matrices
end HadamardCompositeOddSpectrum
