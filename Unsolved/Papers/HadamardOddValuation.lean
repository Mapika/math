import Unsolved.Papers.HadamardPrimeSquareObstruction
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Unsolved.Papers.HadamardIntegralSmith
import Unsolved.Papers.HadamardSingularDet

/-!
# A prime-adic obstruction for integral Gram matrices at odd valuation

In integral Smith coordinates the unit determinant of the ambient Gram
matrix supplies a permutation pairing the elementary-divisor valuations.
The low half gives a self-dual code for the standard dot product over the
prime field. The integral obstruction follows from Richard M. Wilson,
*Codes and modules associated with designs and t-uniform hypergraphs*,
Theorems 5.4 (dual codes in the Smith filtration) and 5.2 (Witt).
-/
namespace HadamardOddValuation

open Matrix
open scoped BigOperators

private theorem complementary {n k : ℕ} {a : Fin n → ℕ} (σ : Equiv.Perm (Fin n))
    (total : 2*(∑ i,a i)=n*(2*k+1)) (h : ∀ i, 2*k+1 ≤ a (σ i)+a i) :
    (∀ i, a (σ i)+a i=2*k+1) ∧ 2*Fintype.card {i // a i≤k}=n := by
  classical
  have eq (i : Fin n) : a (σ i)+a i=2*k+1 := by
    by_contra ne
    have lt : (∑ _ : Fin n, (2*k+1)) < ∑ j : Fin n, (a (σ j)+a j) :=
      Finset.sum_lt_sum (fun j _ => h j)
        ⟨i,Finset.mem_univ i,by have := h i; omega⟩
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Finset.sum_add_distrib,Equiv.sum_comp σ a] at lt
    simp only [Nat.cast_id] at lt
    rw [← total,two_mul] at lt
    exact (lt_irrefl _) lt
  let e : {i // a i≤k} ≃ {i // ¬a i≤k} := σ.subtypeEquiv fun i => by have := eq i; omega
  have hc := Fintype.card_congr e
  rw [Fintype.card_subtype_compl, Fintype.card_fin] at hc
  have le := Fintype.card_subtype_le (fun i : Fin n => a i≤k)
  simp only [Fintype.card_fin] at le
  exact ⟨eq,by omega⟩

private theorem nonzero_permutation {n : ℕ} {K : Type*} [Field K]
    (G : Matrix (Fin n) (Fin n) K) (h : G.det≠0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, G (σ i) i ≠ 0 := by
  classical
  by_contra! hn
  apply h
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨i,hi⟩ := hn σ
  rw [Finset.prod_eq_zero (f:=fun j => G (σ j) j) (Finset.mem_univ i) hi,smul_zero]

private theorem finite_four {p n k : ℕ} [Fact p.Prime] (hp : p%4=3)
    (V : Matrix (Fin n) (Fin n) (ZMod p)) (hv : V.det≠0) (a : Fin n → ℕ)
    (total : 2*(∑ i,a i)=n*(2*k+1))
    (large : ∀ i j, (V*V.transpose) i j ≠ 0 → 2*k+1 ≤ a i+a j) : 4∣n := by
  classical
  obtain ⟨σ,hσ⟩ := nonzero_permutation (V*V.transpose) (by simp [det_mul,hv])
  have half := (complementary σ total (fun i => large _ _ (hσ i))).2
  let m (i : Fin n) : ZMod p := if a i≤k then 1 else 0
  let D := diagonal m * V
  have hr : D.rank=Fintype.card {i // a i≤k} := by
    rw [show D=diagonal m * V by rfl,rank_mul_eq_left_of_det_ne_zero V _ hv,rank_diagonal]
    apply Fintype.card_congr
    exact (Equiv.refl _).subtypeEquiv fun i => by simp [m]
  have hz : D*D.transpose=0 := by
    change (diagonal m * V)*(diagonal m * V).transpose=0
    rw [transpose_mul,diagonal_transpose,← Matrix.mul_assoc,Matrix.mul_assoc (diagonal m) V]
    ext i j
    by_cases x : a i≤k <;> by_cases y : a j≤k
    · have zero : (V*V.transpose) i j=0 := by
        by_contra z
        have := large i j z
        omega
      simp [mul_diagonal,diagonal_mul,m,x,y,zero]
    all_goals simp [mul_diagonal,diagonal_mul,m,x,y]
  have rankHalf : 2*D.rank=n := hr ▸ half
  have hs := HadamardPrimeSquareObstruction.square_discriminant D hz rankHalf
  by_contra nd
  have ho : Odd D.rank := ⟨D.rank/2,by omega⟩
  rw [ho.neg_one_pow] at hs
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hs) hp

private theorem val_pow {p : ℕ} [Fact p.Prime] {x : ℤ} (hx : x ≠ 0) (m : ℕ) :
    padicValInt p (x^m) = m * padicValInt p x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,padicValInt.mul (pow_ne_zero _ hx) hx,ih,Nat.succ_mul]

private theorem val_prod {p : ℕ} [Fact p.Prime] {ι : Type*} (d : ι → ℤ)
    (hd : ∀ i, d i ≠ 0) (t : Finset ι) :
    padicValInt p (∏ i ∈ t,d i) = ∑ i ∈ t,padicValInt p (d i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,padicValInt.mul (hd i)
      (Finset.prod_ne_zero_iff.mpr (fun j _ => hd j)),ih]

/-- Determinant and entrywise valuation comparison after integral Smith basis changes. -/
private theorem smith_four {p n k : ℕ} [hp' : Fact p.Prime] (hp : p%4=3)
    (V B : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
    (hv : ¬(p:ℤ)∣V.det) (hb : ¬(p:ℤ)∣B.det) (hd : ∀ i, d i ≠ 0)
    (hg : (diagonal d*(V*V.transpose))*diagonal d=(p:ℤ)^(2*k+1) • B) : 4∣n := by
  classical
  let f := Int.castRingHom (ZMod p)
  have hp0 : (p:ℤ)≠0 := by exact_mod_cast hp'.out.ne_zero
  have v0 : V.det≠0 := fun h => hv (h ▸ dvd_zero _)
  have b0 : B.det≠0 := fun h => hb (h ▸ dvd_zero _)
  have d0 : (∏ i,d i)≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
  have vm : (V.map f).det≠0 := by
    intro h
    exact hv ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ((f.map_det V).trans h))
  have de := congrArg Matrix.det hg
  simp only [Matrix.det_mul,Matrix.det_diagonal,Matrix.det_transpose,Matrix.det_smul,
    Fintype.card_fin] at de
  have va := congrArg (padicValInt p) de
  rw [padicValInt.mul (mul_ne_zero d0 (mul_ne_zero v0 v0)) d0,
    padicValInt.mul d0 (mul_ne_zero v0 v0),padicValInt.mul v0 v0,
    padicValInt.mul (pow_ne_zero _ (pow_ne_zero _ hp0)) b0,
    val_pow (pow_ne_zero _ hp0),val_pow hp0,padicValInt_self,
    padicValInt.eq_zero_of_not_dvd hv,padicValInt.eq_zero_of_not_dvd hb,val_prod d hd] at va
  have total : 2*(∑ i,padicValInt p (d i))=n*(2*k+1) := by
    simpa only [mul_one,add_zero,zero_add,two_mul] using va
  apply finite_four hp (V.map f) vm (fun i => padicValInt p (d i)) total
  intro i j hij
  let z := (V*V.transpose) i j
  have rz : (z:ZMod p)=(V.map f*(V.map f).transpose) i j := by
    simp [z,f,Matrix.mul_apply]
  have nz : ¬(p:ℤ) ∣ z := fun h => hij (rz.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h))
  have z0 : z≠0 := fun h => nz (h ▸ dvd_zero _)
  have q : (p:ℤ)^(2*k+1) ∣ d i * z * d j := by
    refine ⟨B i j,?_⟩
    simpa [z,Matrix.mul_diagonal,Matrix.diagonal_mul] using congrFun (congrFun hg i) j
  have le := ((padicValInt_dvd_iff (2*k+1) _).mp q).resolve_left
    (mul_ne_zero (mul_ne_zero (hd i) z0) (hd j))
  rwa [padicValInt.mul (mul_ne_zero (hd i) z0) (hd j),
    padicValInt.mul (hd i) z0,padicValInt.eq_zero_of_not_dvd nz,add_zero] at le

/-- Every odd p-adic Gram valuation with nonsingular residual form forces
a multiple of four at primes congruent to three modulo four. -/
theorem four_dvd_of_gram {p n k : ℕ} [hp' : Fact p.Prime] (hp : p%4=3)
    (A B : Matrix (Fin n) (Fin n) ℤ) (hb : ¬(p:ℤ)∣B.det)
    (hg : A*A.transpose=(p:ℤ)^(2*k+1) • B) : 4∣n := by
  classical
  let f := Int.castRingHom (ZMod p)
  have hp0 : (p:ℤ)≠0 := by exact_mod_cast hp'.out.ne_zero
  have b0 : B.det≠0 := fun h => hb (h ▸ dvd_zero _)
  have a0 : A.det≠0 := by
    intro z
    have hh := congrArg Matrix.det hg
    rw [det_mul,det_transpose,det_smul,z,zero_mul] at hh
    exact (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hp0)) b0) hh.symm
  obtain ⟨U,V,d,hU,hV,hd,hUV⟩ := HadamardIntegralSmith.factor A a0
  have unit_nd (x : ℤ) (hx : IsUnit x) : ¬(p:ℤ)∣x :=
    fun dx => (hx.map f).ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dx)
  have new_nd : ¬(p:ℤ)∣(U*B*U.transpose).det := by
    rw [det_mul,det_mul,det_transpose]
    intro hx
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hx
    simp only [Int.cast_mul] at z
    have zu : (U.det:ZMod p)≠0 := (hU.map f).ne_zero
    have zb : (B.det:ZMod p)≠0 := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)
    exact (mul_ne_zero (mul_ne_zero zu zb) zu) z
  apply smith_four hp V (U*B*U.transpose) d (unit_nd _ hV) new_nd hd
  calc
    _ = (diagonal d*V)*(diagonal d*V).transpose := by
      simp [transpose_mul,diagonal_transpose,Matrix.mul_assoc]
    _ = (U*A)*(U*A).transpose := by rw [hUV]
    _ = U*(A*A.transpose)*U.transpose := by simp [transpose_mul,Matrix.mul_assoc]
    _ = _ := by rw [hg,Matrix.mul_smul,Matrix.smul_mul]

#print axioms four_dvd_of_gram

/-- At exact odd order valuation strictly below the modulus valuation,
a modular Hadamard order is a multiple of four. -/
theorem four_dvd_order {p m n k : ℕ} [Fact p.Prime] (hp : p%4=3)
    (hm : p^(2*k+2) ∣ m) (hn : p^(2*k+1) ∣ n) (he : ¬p^(2*k+2) ∣ n)
    (H : HadamardModular.HasMH m n) : 4 ∣ n := by
  classical
  obtain ⟨A, -, hA⟩ := (HadamardModular.hasMH_iff_integer m n).mp H
  obtain ⟨c, hnc⟩ := hn
  have hc : ¬ p ∣ c := by
    rintro ⟨z,hz⟩
    apply he
    exact ⟨z,by rw [hnc,hz,show 2*k+2=2*k+1+1 by omega,pow_succ p (2*k+1),Nat.mul_assoc]⟩
  have g (i j : Fin n) : (A*A.transpose) i j ≡
      (if i=j then (p:ℤ)^(2*k+1)*c else 0) [ZMOD (p:ℤ)^((2*k+1)+1)] := by
    convert (hA i j).of_dvd (show (p:ℤ)^((2*k+1)+1) ∣ (m:ℤ) by exact_mod_cast hm) using 2
    exact_mod_cast hnc.symm
  obtain ⟨B,eq,db,_⟩ := HadamardSingularDet.gram_factor hc A g
  exact four_dvd_of_gram hp A B db eq

#print axioms four_dvd_order

end HadamardOddValuation
