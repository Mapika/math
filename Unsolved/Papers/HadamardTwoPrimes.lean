import Unsolved.Papers.HadamardCoprimeQuarter
import Unsolved.Papers.HadamardPrimePowerAsymptotic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
STATUS: PARTIAL

# Large orders modulo four times a product of two odd primes

At order 4k the coprime-quarter theorem and the unit-predecessor
construction leave two mixed classes. In one of them p divides k and
4k is one modulo q. Over two finite fields we construct odd square
orders whose product is zero modulo p and k modulo q. Tensoring and
propagating at half order completes these classes. The dated literature
check is in TARGETS.md.
-/

namespace HadamardTwoPrimes
open HadamardModular

/-- The zero at p^a is realized by a plane over an extension in
characteristic p, and an independently prescribed unit square modulo v by
a second plane. Neither plane imposes a coprimality condition on the modulus. -/
theorem singular_square {p a v k : ℕ} (hp : p.Prime) (ho : Odd p) (hv : Odd v)
    (hcop : p.Coprime v) (hz : p^a ∣ k) (w : (ZMod v)ˣ)
    (hw : (k:ZMod v)=(w:ZMod v)^2) :
    ∃ s : ℕ, Odd s ∧ s ≡ k [MOD p^a*v] ∧ HasMH (p^a*v) s := by
  classical
  let : NeZero v := ⟨by obtain ⟨j,hj⟩ := hv; omega⟩
  let m := p^a*v
  have hm : Odd m := (ho.pow (n:=a)).mul hv
  let e := m+a+1
  let u := p^e
  let : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p e
  let : Fintype F := Fintype.ofFinite F
  have hF : Fintype.card F=u := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p e (by dsimp [e]; omega)
  have hlarge : m<u := lt_trans (by dsimp [e]; omega : m<e) (Nat.lt_pow_self hp.one_lt)
  have huodd : Odd u := ho.pow
  have Hu : HasMH m (u*u) := by
    simpa [hF] using HadamardSquareSeed.of_field F hm (hF ▸ hlarge) (hF ▸ huodd)
  have hunit := (ZMod.isUnit_iff_coprime u v).mpr (hcop.pow_left e)
  let b := w*hunit.unit⁻¹
  obtain ⟨t,ht,htp,hres⟩ := Nat.forall_exists_prime_gt_and_eq_mod b.isUnit (m+2)
  let : Fact t.Prime := ⟨htp⟩
  have htodd : Odd t := htp.odd_of_ne_two (by omega)
  have Ht : HasMH m (t*t) := HadamardSquareSeed.of_odd_prime hm (by omega) htodd
  have root : (u:ZMod v)*t=w := by
    rw [hres]
    change (u:ZMod v)*((w:ZMod v)*(↑hunit.unit⁻¹:ZMod v))=w
    calc
      _ = (w:ZMod v)*((u:ZMod v)*(↑hunit.unit⁻¹:ZMod v)) := by ring
      _ = w := by
        have cancel := (congrArg (fun z : ZMod v => z*(↑hunit.unit⁻¹:ZMod v))
          hunit.unit_spec.symm).trans hunit.unit.mul_inv
        rw [cancel,mul_one]
  let s := (u*u)*(t*t)
  have hdiv : p^a∣s := (pow_dvd_pow p (show a≤e by dsimp [e]; omega)).trans
    (show u∣s from ⟨u*(t*t),by dsimp [s]; ring⟩)
  refine ⟨s,(huodd.mul huodd).mul (htodd.mul htodd),?_,tensor Hu Ht⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul (hcop.pow_left a)).mp
  refine ⟨hdiv.modEq_zero_nat.trans hz.modEq_zero_nat.symm,?_⟩
  apply (ZMod.natCast_eq_natCast_iff s k v).mp
  push_cast [s]
  rw [hw,← root]; ring

private theorem mixed_half_seed {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hpq : p≠q) (hz : p∣k) (hr : 4*k ≡ 1 [MOD q])
    (hu : IsUnit ((2*k:ℕ)-1 : ZMod (p*q))) :
    ∃ s : ℕ, s ≡ 2*k [MOD 4*(p*q)] ∧ HasMH (p*q) s := by
  by_cases hf : 4∣2*k
  · exact HadamardOddUnitPropagation.paley_seed (hop.mul hoq) hf hu
  let t := ((ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr hoq)).unit
  have ht : (t:ZMod q) = 2 := IsUnit.unit_spec _
  have eq : (k:ZMod q)=(↑t⁻¹:ZMod q)^2 := by
    have he := (ZMod.natCast_eq_natCast_iff (4*k) 1 q).mpr hr
    push_cast at he
    apply (t.isUnit.pow 2).mul_left_cancel
    rw [show (t:ZMod q)^2=4 by rw [ht]; ring,he]
    rw [← show (t:ZMod q)^2=4 by rw [ht]; ring]
    simp [← mul_pow]
  obtain ⟨s,hs,hsr,H⟩ := singular_square (a:=1) hp hop hoq
    ((Nat.coprime_primes hp hq).mpr hpq) (by simpa using hz) t⁻¹ eq
  simp only [pow_one] at hsr H
  have h4 : (4:ℕ).Coprime (p*q) := (Nat.coprime_two_left.mpr (hop.mul hoq)).pow_left 2
  refine ⟨2*s,(Nat.modEq_and_modEq_iff_modEq_mul h4).mp ⟨?_,hsr.mul_left 2⟩,
    tensor (HadamardEvenSeed.order_two _) H⟩
  obtain ⟨j,hj⟩ := hs
  change (2*s)%4=(2*k)%4
  omega

/-- The half-order predecessor is a unit in a mixed class, even when
the predecessors at the original order or the quarter order are nonunits. -/
private theorem apply_mixed {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hpq : p≠q) (hz : p∣k) (hr : 4*k ≡ 1 [MOD q])
    (hk : 0<k)
    (propagate : IsUnit ((2*k:ℕ)-1 : ZMod (p*q)) →
      (∃ s : ℕ, s ≡ 2*k [MOD 4*(p*q)] ∧ HasMH (p*q) s) → HasMH (p*q) (2*k)) :
    HasMH (4*(p*q)) (4*k) := by
  have hkp : 2*k ≡ 0 [MOD p] := (hz.trans (dvd_mul_left k 2)).modEq_zero_nat
  have unitAt (l : ℕ) (hl : l.Prime) (hn : ¬ 2*k ≡ 1 [MOD l]) : (2*k-1).Coprime l := by
    apply (hl.coprime_iff_not_dvd.mpr _).symm
    exact fun h => hn (((Nat.modEq_iff_dvd' (by omega : 1≤2*k)).mpr h).symm)
  have up := unitAt p hp (fun h => hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (h.symm.trans hkp)))
  have uq := unitAt q hq (by
    intro h
    have hsame : 4*k ≡ 2 [MOD q] := by convert h.mul_left 2 using 1; ring
    have one : 1 ≡ 2 [MOD q] := hr.symm.trans hsame
    exact hq.not_dvd_one one.dvd')
  have hu := (ZMod.isUnit_iff_coprime (2*k-1) (p*q)).mpr (up.mul_right uq)
  have hu' : IsUnit ((2*k:ℕ)-1 : ZMod (p*q)) := by
    simpa only [Nat.cast_sub (by omega : 1≤2*k),Nat.cast_one] using hu
  have H := propagate hu' (mixed_half_seed hp hq hop hoq hpq hz hr hu')
  have H' := tensor_scale (HadamardEvenSeed.order_two 0)
    (HadamardPrimePowerAsymptotic.even_modulus_lift (hop.mul hoq) ⟨k,by omega⟩ H)
  convert H' using 1 <;> ring


private theorem one_divides {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : ¬ n.Coprime (p*q)) : p∣n ∨ q∣n := by
  by_contra! hh
  exact h ((hp.coprime_iff_not_dvd.mpr hh.1).symm.mul_right (hq.coprime_iff_not_dvd.mpr hh.2).symm)

private theorem incompatible {l k : ℕ} (hl : l.Prime) (hk : 0<k) (hd : l∣k) :
    ¬ l∣4*k-1 := by
  intro h
  have e : 4*k ≡ 1 [MOD l] := ((Nat.modEq_iff_dvd' (by omega : 1≤4*k)).mpr h).symm
  have z : 4*k ≡ 0 [MOD l] := (hd.trans (dvd_mul_left k 4)).modEq_zero_nat
  exact hl.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (e.symm.trans z))

/-- At four times any product of two odd primes, all sufficiently large
multiples of four occur, including those divisible by either prime. -/
theorem eventually_all {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) :
    ∃ B : ℕ, ∀ k : ℕ, B≤k → HasMH (4*(p*q)) (4*k) := by
  by_cases same : p=q
  · subst q
    obtain ⟨B,hB⟩ := HadamardPrimePowerAsymptotic.eventually_four_prime_power hp hop 2 (by decide)
    exact ⟨B,fun k hk => by simpa only [pow_two] using hB (4*k) (by omega) (dvd_mul_right _ _)⟩
  let m := p*q
  have hodd : Odd m := hop.mul hoq
  obtain ⟨C,hC⟩ := HadamardCoprimeQuarter.eventually_coprime_quarter hodd
  obtain ⟨U,hU⟩ := HadamardUnitClasses.eventually_unit (m:=4*m)
    (Nat.mul_pos (by decide) (Nat.mul_pos hp.pos hq.pos)) (dvd_mul_right _ _)
  obtain ⟨T,hT⟩ := HadamardOddUnitPropagation.uniform_seed_threshold hodd
  refine ⟨max C (max U T)+1,?_⟩
  intro k hlarge
  have hk : 0<k := by omega
  by_cases hc : k.Coprime m
  · exact hC k (by omega) hc
  by_cases hu : (4*k-1).Coprime m
  · have he : Odd (4*k-1) := ⟨2*k-1,by omega⟩
    have h4 : (4*k-1).Coprime 4 := (Nat.coprime_two_right.mpr he).pow_right 2
    have hunit := (ZMod.isUnit_iff_coprime (4*k-1) (4*m)).mpr (h4.mul_right hu)
    apply hU _ (by omega) (dvd_mul_right _ _)
    simpa only [Nat.cast_sub (by omega : 1≤4*k),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hunit
  have zeros := one_divides hp hq hc
  have ones := one_divides hp hq hu
  rcases zeros with h|h
  · have h' := ones.resolve_left (incompatible hp hk h)
    exact apply_mixed hp hq hop hoq same h (((Nat.modEq_iff_dvd' (by omega)).mpr h').symm)
      hk (hT _ (by omega))
  · have h' := ones.resolve_right (incompatible hq hk h)
    have prop := hT (2*k) (by omega)
    have changeM : m=q*p := Nat.mul_comm p q
    rw [Nat.mul_comm p q]
    exact apply_mixed hq hp hoq hop (Ne.symm same) h (((Nat.modEq_iff_dvd' (by omega)).mpr h').symm) hk (changeM ▸ prop)

/-- The same integer matrix works simultaneously at all divisors of 4pq. -/
theorem integer_matrices {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → 4∣n →
      ∃ H : Matrix (Fin n) (Fin n) ℤ, (∀ i j, H i j=1 ∨ H i j= -1) ∧
        ∀ m : ℕ, m∣4*(p*q) → ∀ i j,
          (H*H.transpose) i j ≡ (if i=j then (n:ℤ) else 0) [ZMOD m] := by
  obtain ⟨B,hB⟩ := eventually_all hp hq hop hoq
  refine ⟨4*B,?_⟩
  rintro _ hn ⟨k,rfl⟩
  obtain ⟨H,hs,hg⟩ := (hasMH_iff_integer _ _).mp (hB k (by omega))
  exact ⟨H,hs,fun m hd i j => (hg i j).of_dvd (by exact_mod_cast hd)⟩

#print axioms singular_square
#print axioms eventually_all
#print axioms integer_matrices

end HadamardTwoPrimes
