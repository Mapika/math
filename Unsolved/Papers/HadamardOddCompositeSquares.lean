import Unsolved.Papers.HadamardOddUnitPropagation
import Unsolved.Papers.HadamardProjectiveDesign
import Unsolved.Papers.HadamardSquareSeed

/-!
# Unit-square orders at every fixed odd modulus

For odd orders coprime to the modulus, the determinant forces the order to
be a square. A signed projective design gives a residue-preserving step;
tensoring an affine-plane prime-square seed with elementary matrices gives
base orders. For the prime-modulus question see Kuperberg (https://arxiv.org/abs/1409.0148).
-/

namespace HadamardOddCompositeSquares
open HadamardModular HadamardProjectiveDesign
open scoped BigOperators HadamardProjectiveDesign

theorem block_dimension {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) :
    ∃ d : ℕ, 0<d ∧ (∑ i ∈ Finset.range d, (u:ZMod m)^i) = 0 ∧ (u:ZMod m)^d = 1 := by
  let f := orderOf u
  have hf : 0<f := orderOf_pos u
  have hp : (u:ZMod m)^f=1 := by
    simpa only [f,Units.val_pow_eq_pow_val,Units.val_one] using
      congrArg (fun a : (ZMod m)ˣ => (a:ZMod m)) (pow_orderOf_eq_one u)
  have rep (t : ℕ) : (∑ i ∈ Finset.range (f*t), (u:ZMod m)^i) =
      (t:ZMod m) * ∑ i ∈ Finset.range f, (u:ZMod m)^i := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ,Finset.sum_range_add,ih]
      simp only [pow_add,pow_mul,hp,one_pow,one_mul,Nat.cast_succ,add_mul]
  refine ⟨f*m,Nat.mul_pos hf (NeZero.pos m),?_,?_⟩
  · rw [rep, ZMod.natCast_self,zero_mul]
  · rw [pow_mul,hp,one_pow]

/-- A projective increment at any positive modulus, given a prime of the
specified unit class. This includes even moduli and nonunit target residues. -/
theorem projective_step_of_prime {m : ℕ} [NeZero m] (u : (ZMod m)ˣ)
    (q : ℕ) [Fact q.Prime] (hqu : (q:ZMod m)=u) :
    ∃ D : ℕ, 0<D ∧ (D:ZMod m)=0 ∧ ∀ n : ℕ,
      (n:ZMod m)=4*(↑u⁻¹:ZMod m) → HasMH m n → HasMH m (n+D) := by
  classical
  have hq := (Fact.out : q.Prime).pos
  obtain ⟨d,hd,hk,hu⟩ := block_dimension u
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let v := pointsOfRank q (s+2)
  have sums (a : ℕ) : (pointsOfRank q a : ZMod m) = ∑ i ∈ Finset.range a,(u:ZMod m)^i := by
    simp [pointsOfRank,hqu]
  have hv : (v:ZMod m)=1 := by
    change (pointsOfRank q ((s+1)+1) : ZMod m) = 1
    rw [sums,Finset.sum_range_succ,hk,hu,zero_add]
  have hdesign : 4*((pointsOfRank q (s+1) : ZMod m)-pointsOfRank q s) = 4*(↑u⁻¹:ZMod m) := by
    rw [sums,Finset.sum_range_succ,sums,add_sub_cancel_left]
    have he : (u:ZMod m)^s=(↑u⁻¹:ZMod m) := by
      apply u.isUnit.mul_left_cancel
      rw [← pow_succ',hu,u.mul_inv]
    rw [he]
  have hvgt : 1<v := by
    change 1 < ∑ i ∈ Finset.range ((s+1)+1),q^i
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have h1 : 0<q^s := by positivity
    have h2 : 0<q^(s+1) := by positivity
    omega
  let D := v-1
  have hvD : D+1=v := by dsimp [D]; omega
  have hD : (D : ZMod m)=0 := by
    have hh := congrArg (fun z : ℕ => (z:ZMod m)) hvD
    push_cast at hh
    rw [hv] at hh
    linear_combination hh
  refine ⟨D, by dsimp [D]; omega, hD, ?_⟩
  intro n nr H
  cases n with
  | zero => exact base_zero _ (by simpa using hD)
  | succ n =>
    let A := incidence (ZMod q) (s+1) (ZMod m)
    obtain ⟨hb,hr,_,hp⟩ := incidence_counts (F:=ZMod q) (d:=s+1) (ZMod m)
    have hc : Fintype.card (Points (ZMod q) (s+1)) = v := by rw [point_count,ZMod.card]
    have row (i) : ∑ t,A i t=0 := by simpa only [A,ZMod.card,sums,hk] using hr i
    have pair (i j) (hij : i≠j) : ∑ t,A i t*A j t=(pointsOfRank q s:ZMod m) := by
      simpa only [A,ZMod.card,Nat.add_sub_cancel] using hp i j hij
    let S (i j : Points (ZMod q) (s+1)) := 1-2*A i j
    have sign : SignMatrix S := by
      intro i j
      rcases hb i j with h|h
      · left; change A i j = 0 at h; simp [S,h]
      · right; change A i j = 1 at h; simp only [S,h,mul_one]; ring
    have sr (i) : ∑ t,S i t=1 := by
      simp only [S,Finset.sum_sub_distrib,← Finset.mul_sum,row,mul_zero,sub_zero,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,hc,hv]
    have sp (i j) (hij : i≠j) : ∑ t,S i t*S j t= -(n:ZMod m) := by
      have e (t) : S i t*S j t=4*(A i t*A j t)-2*A i t-2*A j t+1 := by dsimp [S]; ring
      simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,row,pair i j hij,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,hc,hv,mul_zero,sub_zero]
      rw [sums (s+1),hk] at hdesign
      push_cast at nr
      linear_combination nr - hdesign
    have joined := extend_sign H S sign sr sp (hc ▸ hv)
    rw [hc,← hvD] at joined
    convert joined using 1; omega

/-- For every unit r at an odd modulus, one positive fixed increment divisible
by the modulus preserves modular Hadamard matrices of order r. -/
theorem projective_step {m : ℕ} (hm : Odd m) (r : (ZMod m)ˣ) :
    ∃ D : ℕ, 0<D ∧ (D:ZMod m)=0 ∧
      ∀ n : ℕ, (n:ZMod m)=r → HasMH m n → HasMH m (n+D) := by
  have hmpos : 0<m := by obtain ⟨j,hj⟩ := hm; omega
  let : NeZero m := ⟨hmpos.ne'⟩
  have htwo : IsUnit (2 : ZMod m) :=
    (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm)
  let u : (ZMod m)ˣ := htwo.unit^2*r⁻¹
  obtain ⟨q,_,hprime,_,hqu⟩ := HadamardOddUnitPropagation.prime_three hm u 2
  let : Fact q.Prime := ⟨hprime⟩
  have he : 4*(↑u⁻¹:ZMod m) = r := by
    apply u.isUnit.mul_right_cancel
    rw [mul_assoc,u.inv_mul, mul_one]
    simp [u,pow_two,mul_comm]
    ring
  simpa only [he] using projective_step_of_prime u q hqu

/-- A residue-preserving increment at modulus four times an odd modulus.
The quarter-order may be any unit modulo the odd part. -/
theorem coprime_quarter_step {m k : ℕ} (hm : Odd m) (hk : k.Coprime m) :
    ∃ D : ℕ, 0<D ∧ (4*m) ∣ D ∧ ∀ n : ℕ, n ≡ 4*k [MOD 4*m] →
      HasMH (4*m) n → HasMH (4*m) (n+D) := by
  have hmpos : 0<m := by obtain ⟨j,hj⟩ := hm; omega
  let : NeZero (4*m) := ⟨by positivity⟩
  have hu := (ZMod.isUnit_iff_coprime k m).mpr hk
  obtain ⟨q,hq,hprime,h4,hr⟩ := HadamardOddUnitPropagation.prime_three hm hu.unit⁻¹ 2
  let : Fact q.Prime := ⟨hprime⟩
  have hc4 : q.Coprime 4 := (show q ≡ 3 [MOD 4] from h4).gcd_eq.trans (by decide)
  have hcm : q.Coprime m := (ZMod.isUnit_iff_coprime q m).mp (hr ▸ hu.unit⁻¹.isUnit)
  have hunit := (ZMod.isUnit_iff_coprime q (4*m)).mpr (hc4.mul_right hcm)
  have hprod : k*q ≡ 1 [MOD m] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [Nat.cast_mul,hr,Nat.cast_one,hu.unit_spec] using hu.unit.mul_inv
  have h4prod := (ZMod.natCast_eq_natCast_iff ..).mpr (hprod.mul_left' 4)
  obtain ⟨D,hDpos,hD,step⟩ := projective_step_of_prime hunit.unit q hunit.unit_spec.symm
  refine ⟨D,hDpos,(ZMod.natCast_eq_zero_iff ..).mp hD,fun n hn H => step n ?_ H⟩
  rw [(ZMod.natCast_eq_natCast_iff ..).mpr hn]
  apply hunit.unit.isUnit.mul_right_cancel
  rw [mul_assoc,hunit.unit.inv_mul,mul_one,hunit.unit_spec]
  push_cast at h4prod ⊢
  simpa only [mul_assoc] using h4prod

/-- The fixed prime-square order and the positive projective increment are
coprime, so the two-generator Frobenius theorem supplies every large order
in the required residue class. -/
theorem square_class {m : ℕ} (hm : Odd m) (r : (ZMod m)ˣ) (hs : IsSquare (r:ZMod m)) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (n:ZMod m)=r → HasMH m n := by
  classical
  have hmpos : 0<m := by obtain ⟨j,hj⟩ := hm; omega
  let : NeZero m := ⟨hmpos.ne'⟩
  obtain ⟨D,hDpos,hD,step⟩ := projective_step hm r
  obtain ⟨x,hx⟩ := hs
  have hxunit : IsUnit x := isUnit_mul_self_iff.mp (hx ▸ r.isUnit)
  have htwo : IsUnit (2 : ZMod m) :=
    (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm)
  let a := hxunit.unit*htwo.unit⁻¹
  obtain ⟨t,ht,hprime,_,hta⟩ := HadamardOddUnitPropagation.prime_three hm a (m+D+2)
  let : Fact t.Prime := ⟨hprime⟩
  have hT := HadamardSquareSeed.of_odd_prime hm (show m<t by omega) (hprime.odd_of_ne_two (by omega))
  have htD : t.Coprime D := hprime.coprime_iff_not_dvd.mpr
    (fun h => (not_le.mpr (show D<t by omega)) (Nat.le_of_dvd hDpos h))
  have hc : Nat.Coprime (t*t) D := htD.mul_left htD
  have hTunit : IsUnit ((t*t:ℕ):ZMod m) := by rw [Nat.cast_mul,hta]; exact a.isUnit.mul a.isUnit
  have h2x : 2*(t:ZMod m)=x := by
    calc
      _ = (htwo.unit:ZMod m)*(a:ZMod m) := by rw [htwo.unit_spec,hta]
      _ = x := by simp [a,mul_left_comm]
  have hTr : ((t*t:ℕ):ZMod m)*4=r := by
    rw [hx,← h2x,Nat.cast_mul]; ring
  refine ⟨(t*t-1)*(D-1), ?_⟩
  intro n hn hnr
  obtain ⟨i,j,hij⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le (t*t) D n
    (by simp [hc.gcd_eq_one]) hn
  have hbase : (((t*t)*i:ℕ):ZMod m)=r := by
    have he := congrArg (fun z : ℕ => (z:ZMod m)) hij
    push_cast at he ⊢
    rw [hD,hnr] at he
    simpa [mul_comm] using he
  have hi : (i : ZMod m) = 4 := by
    apply hTunit.mul_left_cancel
    simpa only [Nat.cast_mul] using hbase.trans hTr.symm
  have seed := tensor hT (base_four i hi)
  have grow (k : ℕ) : HasMH m ((t*t)*i+D*k) := by
    induction k with
    | zero => simpa using seed
    | succ k ih =>
      have he : (((t*t)*i+D*k:ℕ):ZMod m)=r := by
        rw [Nat.cast_add,Nat.cast_mul D,hD,zero_mul,add_zero,hbase]
      simpa only [Nat.mul_succ,Nat.add_assoc] using step _ he ih
  have hsum : (t*t)*i+D*j=n := by simpa only [mul_comm (t*t) i,mul_comm D j] using hij
  exact (congrArg (HasMH m) hsum).mp (grow j)

/-- A single threshold at a fixed odd modulus works throughout the invertible
square residue classes, including orders of either parity. -/
theorem eventually_unit_squares {m : ℕ} (hm : Odd m) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → IsUnit (n:ZMod m) → IsSquare (n:ZMod m) → HasMH m n := by
  have hmpos : 0<m := by obtain ⟨j,hj⟩ := hm; omega
  let good (r : Fin m) := IsUnit (r.val:ZMod m) ∧ IsSquare (r.val:ZMod m)
  obtain ⟨B,hB⟩ := HadamardSemigroup.finite_class_threshold (P:=HasMH m) hmpos good (by
    rintro r ⟨hu,hs⟩
    obtain ⟨B,h⟩ := square_class hm hu.unit (hu.unit_spec.symm ▸ hs)
    exact ⟨B,fun n hn hr => h n hn ((ZMod.natCast_eq_natCast_iff ..).mpr hr |>.trans hu.unit_spec.symm)⟩)
  refine ⟨B,fun n hn hu hs => hB n hn ?_⟩
  change IsUnit ((n%m:ℕ):ZMod m) ∧ IsSquare ((n%m:ℕ):ZMod m)
  simpa using And.intro hu hs

/-- At odd orders coprime to m the determinant gives the converse without
requiring that the coefficient ring be a field. -/
theorem square_of_odd_unit {m n : ℕ} (hn : Odd n) (hu : IsUnit (n:ZMod m)) (H : HasMH m n) :
    IsSquare (n : ZMod m) := by
  obtain ⟨A,hA⟩ := H
  have gram : A*A.transpose=(n:ZMod m) • (1:Matrix (Fin n) (Fin n) (ZMod m)) := by
    ext i j; by_cases h : i=j <;> simpa [Matrix.mul_apply,Matrix.one_apply,h] using hA.gram i j
  have hd : A.det*A.det=(n:ZMod m)^n := by
    simpa [Matrix.det_mul,Matrix.det_transpose,Matrix.det_smul] using congrArg Matrix.det gram
  obtain ⟨k,hk⟩ := hn
  let u := hu.unit^k
  have hv : (u:ZMod m)=(n:ZMod m)^k := by simp [u]
  refine ⟨A.det*(↑u⁻¹:ZMod m), ?_⟩
  symm
  calc
    _ = (n:ZMod m)^(2*k+1)*((↑u⁻¹:ZMod m)*(↑u⁻¹:ZMod m)) := by
      rw [← hk,← hd]; ring
    _ = _ := by
      rw [pow_succ,pow_mul',sq,← hv]
      simp [mul_comm,mul_assoc]

/-- The eventual equivalence for all odd coprime orders, directly for integer
sign matrices and their Gram congruence. -/
theorem odd_coprime_spectrum {m : ℕ} (hm : Odd m) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → Odd n → n.Coprime m →
      (IsSquare (n:ZMod m) ↔ ∃ H : Matrix (Fin n) (Fin n) ℤ,
        (∀ i j,H i j=1 ∨ H i j= -1) ∧
        ∀ i j,(H*H.transpose) i j ≡ (if i=j then (n:ℤ) else 0) [ZMOD m]) := by
  obtain ⟨B,hB⟩ := eventually_unit_squares hm
  refine ⟨B,fun n hn ho hc => ?_⟩
  rw [← hasMH_iff_integer]
  have hu := (ZMod.isUnit_iff_coprime n m).mpr hc
  exact ⟨hB n hn hu, square_of_odd_unit ho hu⟩

#print axioms projective_step_of_prime
#print axioms projective_step
#print axioms coprime_quarter_step
#print axioms eventually_unit_squares
#print axioms odd_coprime_spectrum

end HadamardOddCompositeSquares
