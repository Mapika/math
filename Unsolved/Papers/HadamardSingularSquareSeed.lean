import Unsolved.Papers.HadamardProductNet
import Unsolved.Papers.HadamardOddCompositeSquares
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Every square residue at every odd modulus has an odd square-order seed

For a prime factor p of the desired root, pair directions of the affine
planes of orders p and b, where b is a larger prime congruent to two
modulo m. The product-net matrix has order (pb)². An affine-plane seed
in the inverse class of two corrects the unit factor. Tensoring these
prime-factor seeds handles singular roots without restricting valuations.
-/
namespace HadamardSingularSquareSeed
open HadamardModular

private theorem unit_seed {m : ℕ} (hm : Odd m) (u : (ZMod m)ˣ) :
    ∃ t : ℕ, Odd t ∧ (t:ZMod m)=u ∧ HasMH m (t*t) := by
  obtain ⟨t,ht,hp,_,hr⟩ := HadamardOddUnitPropagation.prime_three hm u (m+2)
  let : Fact t.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two (by omega)
  exact ⟨t,ho,hr,HadamardSquareSeed.of_odd_prime hm (by omega) ho⟩

theorem root_seed {m : ℕ} (hm : Odd m) (x : ℕ) :
    ∃ t : ℕ, Odd t ∧ (t:ZMod m)=x ∧ HasMH m (t*t) := by
  have h2 : IsUnit (2:ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm)
  induction x using Nat.recOnMul with
  | zero => exact ⟨m,hm,by simp,base_zero _ (by simp)⟩
  | one => exact ⟨1,by decide,by simp,by
        change HasMH m 1
        exact ⟨fun _ _ => 1,fun _ _ => Or.inl rfl,fun i j h => (h (Subsingleton.elim i j)).elim⟩⟩
  | prime p hp =>
    by_cases h : p=2
    · subst p
      simpa only [h2.unit_spec,Nat.cast_ofNat] using unit_seed hm h2.unit
    obtain ⟨b,hb,hbp,_,hbr⟩ := HadamardOddUnitPropagation.prime_three hm h2.unit (p+2)
    let : Fact p.Prime := ⟨hp⟩
    let : Fact b.Prime := ⟨hbp⟩
    obtain ⟨f⟩ : Nonempty (ZMod p ↪ ZMod b) := Function.Embedding.nonempty_of_card_le (by
      simp only [ZMod.card]; omega)
    have eb : (b:ZMod m)=2 := hbr.trans h2.unit_spec
    obtain ⟨a,hoa,ha,HA⟩ := unit_seed hm h2.unit⁻¹
    have H : HasMH m ((p*b)^2) := by
      simpa only [ZMod.card] using HadamardProductNet.square f (m:=m) (by simp [eb,mul_comm])
    refine ⟨(p*b)*a,((hp.odd_of_ne_two h).mul (hbp.odd_of_ne_two (by omega))).mul hoa,?_,?_⟩
    · push_cast; rw [mul_assoc,hbr,ha,h2.unit.mul_inv,mul_one]
    · convert tensor H HA using 1; ring
  | mul a b ha hb =>
    obtain ⟨s,hs,hsa,HS⟩ := ha
    obtain ⟨t,ht,htb,HT⟩ := hb
    exact ⟨s*t,hs.mul ht,by push_cast; rw [hsa,htb],by convert tensor HS HT using 1; ring⟩

/-- Adjusting the order modulo four with a matrix of order one modulo m
gives a seed in the full progression required for propagation. -/
theorem seed {m n : ℕ} (hm : Odd m) (hs : IsSquare (n:ZMod m)) :
    ∃ s : ℕ,s ≡ n [MOD 4*m] ∧ HasMH m s := by
  have hmpos : 0<m := by obtain ⟨j,h⟩ := hm; omega
  let : NeZero m := ⟨hmpos.ne'⟩
  have h4m : (4:ℕ).Coprime m := (Nat.coprime_two_left.mpr hm).pow_left 2
  obtain ⟨x,hx⟩ := hs
  obtain ⟨t,ht,htx,H⟩ := root_seed hm x.val
  rw [ZMod.natCast_zmod_val] at htx
  obtain ⟨N,hN⟩ := HadamardOddCompositeSquares.eventually_unit_squares hm
  let z := Nat.chineseRemainder h4m n 1
  let a : ℕ := z.val + 4*m*N
  have zz : a ≡ z.val [MOD 4*m] := by simp [Nat.ModEq,a]
  have za := (zz.of_mul_left 4).trans z.property.2
  have ea : (a:ZMod m)=1 := by simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr za
  have HA := hN a (Nat.le_trans (Nat.le_mul_of_pos_left N (by positivity : 0<4*m)) (Nat.le_add_left ..))
    (ea ▸ isUnit_one) (ea ▸ IsSquare.one)
  refine ⟨(t*t)*a,(Nat.modEq_and_modEq_iff_modEq_mul h4m).mp ⟨?_,?_⟩,tensor H HA⟩
  · have ht4 : (t*t) ≡ 1 [MOD 4] := by
      obtain ⟨j,hj⟩ := ht
      change (t*t)%4=1
      rw [Nat.mul_mod]
      have alt : t%4=1 ∨ t%4=3 := by omega
      rcases alt with h|h <;> rw [h]
    simpa only [one_mul] using ht4.mul ((zz.of_mul_right m).trans z.property.1)
  · apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
    push_cast; rw [ea,mul_one,htx,hx]

/-- Singular and regular square classes both propagate when their
predecessor is a unit modulo the odd modulus. -/
theorem eventually_square_predecessor {m : ℕ} (hm : Odd m) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → IsUnit ((n:ZMod m)-1) → IsSquare (n:ZMod m) → HasMH m n := by
  obtain ⟨N,hN⟩ := HadamardOddUnitPropagation.uniform_seed_threshold hm
  exact ⟨N,fun n hn hu hs => hN n hn hu (seed hm hs)⟩

#print axioms root_seed
#print axioms seed
#print axioms eventually_square_predecessor
end HadamardSingularSquareSeed
