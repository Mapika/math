import Unsolved.Papers.HadamardPrimePowerLift
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Induction

/-!
# A determinant obstruction at singular odd orders

If an integer matrix has Gram matrix congruent to n times the identity
modulo an odd prime power, its odd size n is a square modulo that
prime power. Dividing the *integral* Gram by the exact power of p
in n preserves the unit discriminant modulo p.
-/

namespace HadamardSingularDet

private theorem strip_square {p : ℕ} (hp : p.Prime) (y : ℤ) (hy : ¬ (p:ℤ)∣y)
    (j : ℕ) (x : ℤ) (eq : x*x=(p:ℤ)^j*y) : Even j ∧ IsSquare y := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  induction j using Nat.strong_induction_on generalizing x with
  | h j ih =>
    cases j with
    | zero => exact ⟨⟨0,rfl⟩,⟨x,by simpa using eq.symm⟩⟩
    | succ i =>
      have div : (p:ℤ)∣x*x := eq ▸ ⟨(p:ℤ)^i*y,by ring⟩
      obtain ⟨z,hz⟩ := (hp'.dvd_mul.mp div).elim id id
      have reduced : (p:ℤ)*(z*z)=(p:ℤ)^i*y := by
        apply mul_left_cancel₀ hp'.ne_zero
        rw [hz,pow_succ] at eq
        linear_combination eq
      cases i with
      | zero => exact False.elim (hy ⟨z*z,by simpa using reduced.symm⟩)
      | succ i =>
        have small : z*z=(p:ℤ)^i*y := by
          apply mul_left_cancel₀ hp'.ne_zero
          rw [pow_succ] at reduced
          linear_combination reduced
        obtain ⟨⟨s,hs⟩,sq⟩ := ih i (by omega) z small
        exact ⟨⟨s+1,by omega⟩,sq⟩

/-- Divide the integral Gram by its exact common prime power and retain
the unit determinant of the residual matrix in any dimension. -/
theorem gram_factor {p n s c : ℕ} [Fact p.Prime] (hc : ¬p∣c)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (gram : ∀ i j, (A*A.transpose) i j ≡ (if i=j then (p:ℤ)^s*c else 0) [ZMOD (p:ℤ)^(s+1)]) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, A*A.transpose=(p:ℤ)^s • B ∧
      ¬(p:ℤ)∣B.det ∧ (B.det:ZMod p)=(c:ZMod p)^n := by
  classical
  have hg (i j : Fin n) := Int.modEq_iff_dvd.mp (gram i j).symm
  choose E hE using hg
  let B : Matrix (Fin n) (Fin n) ℤ := (c:ℤ) • (1:Matrix (Fin n) (Fin n) ℤ)+(p:ℤ) • (show Matrix (Fin n) (Fin n) ℤ from E)
  have eq : A*A.transpose=(p:ℤ)^s • B := by
    ext i j
    have h := hE i j
    change (A*A.transpose) i j=(p:ℤ)^s*((c:ℤ)*(1:Matrix (Fin n) (Fin n) ℤ) i j+(p:ℤ)*E i j)
    by_cases hi : i=j <;> simp only [Matrix.one_apply,hi,if_true,if_false,pow_succ,
      mul_one,mul_zero,zero_add] at h ⊢ <;> linear_combination h
  let f := Int.castRingHom (ZMod p)
  have red : B.map f = (c:ZMod p) • (1:Matrix (Fin n) (Fin n) (ZMod p)) := by
    ext i j
    change (((c:ℤ)*(1:Matrix (Fin n) (Fin n) ℤ) i j+(p:ℤ)*E i j : ℤ):ZMod p) =
      (c:ZMod p)*(1:Matrix (Fin n) (Fin n) (ZMod p)) i j
    by_cases h : i=j <;> simp [Matrix.one_apply,h]
  have db : (B.det:ZMod p)=(c:ZMod p)^n := by
    calc
      _ = (B.map f).det := f.map_det B
      _ = _ := by rw [red,Matrix.det_smul]; simp
  have hc0 : (c:ZMod p)≠0 := fun e => hc ((ZMod.natCast_eq_zero_iff ..).mp e)
  have hdb : ¬(p:ℤ) ∣ B.det := by
    intro d
    exact pow_ne_zero n hc0 (db.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr d))
  exact ⟨B,eq,hdb,db⟩

/-- After dividing the integral Gram by p^s, its determinant is a unit
congruent to c^n modulo p. At odd size this detects both the parity of s
and the unit square class of c. -/
theorem singular_unit {p n s c : ℕ} [Fact p.Prime] (ho : Odd n) (hc : ¬p∣c)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (gram : ∀ i j, (A*A.transpose) i j ≡ (if i=j then (p:ℤ)^s*c else 0) [ZMOD (p:ℤ)^(s+1)]) :
    Even s ∧ IsSquare (c:ZMod p) := by
  classical
  let hp := (Fact.out : p.Prime)
  obtain ⟨B,eq,hdb,db⟩ := gram_factor hc A gram
  have hc0 : (c:ZMod p)≠0 := fun e => hc ((ZMod.natCast_eq_zero_iff ..).mp e)
  have detEq : A.det*A.det=(p:ℤ)^(s*n)*B.det := by
    have h := congrArg Matrix.det eq
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul] at h
    simpa only [Fintype.card_fin, smul_eq_mul, pow_mul] using h
  obtain ⟨par,⟨b,hb⟩⟩ := strip_square hp B.det hdb (s*n) A.det detEq
  refine ⟨(Nat.even_mul.mp par).resolve_right (Nat.not_even_iff_odd.mpr ho),?_⟩
  obtain ⟨j,hj⟩ := ho
  have h := congrArg (fun t : ℤ => (t:ZMod p)) hb
  change (B.det:ZMod p)=((b*b:ℤ):ZMod p) at h
  rw [db,Int.cast_mul,hj,pow_succ,pow_mul',sq] at h
  refine ⟨(b:ZMod p)/(c:ZMod p)^j,?_⟩
  field_simp
  linear_combination h

/-- Necessity for every exponent, including the zero and singular classes. -/
theorem square_of_odd {p n : ℕ} [Fact p.Prime] (e : ℕ) (hpodd : Odd p)
    (hn : Odd n) (H : HadamardModular.HasMH (p^e) n) : IsSquare (n:ZMod (p^e)) := by
  have hp := (Fact.out : p.Prime)
  have hn0 : n≠0 := by obtain ⟨k,hk⟩ := hn; omega
  obtain ⟨s,c,hc,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.ne_one
  by_cases he : e≤s
  · have dvd : p^e ∣ n := eq ▸ (pow_dvd_pow p he).trans (dvd_mul_right _ _)
    rw [(ZMod.natCast_eq_zero_iff ..).mpr dvd]
    exact ⟨0,by simp⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
  obtain ⟨A,_,hA⟩ := (HadamardModular.hasMH_iff_integer ..).mp H
  have gram (i j) : (A*A.transpose) i j ≡ (if i=j then (p:ℤ)^s*c else 0) [ZMOD (p:ℤ)^(s+1)] := by
    have hh := (hA i j).of_dvd (show (p:ℤ)^(s+1)∣((p^(t+1):ℕ):ℤ) by
      push_cast; exact pow_dvd_pow _ (by omega))
    have heq := congrArg (fun k : ℕ => (k:ℤ)) eq
    push_cast at heq
    rwa [heq] at hh
  obtain ⟨⟨a,ha⟩,sq⟩ := singular_unit hn hc A gram
  have hu : IsUnit (c:ZMod (p^(t+1))) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hc
  obtain ⟨v,hv⟩ := HadamardPrimePowerLift.square_lift t hpodd hu.unit (by
    simpa only [hu.unit_spec,map_natCast] using sq)
  have hv' := congrArg (fun x : (ZMod (p^(t+1)))ˣ => (x:ZMod (p^(t+1)))) hv
  simp only [hu.unit_spec,Units.val_pow_eq_pow_val] at hv'
  refine ⟨(p:ZMod (p^(t+1)))^a*(v:ZMod (p^(t+1))),?_⟩
  have hn' := congrArg (fun d : ℕ => (d:ZMod (p^(t+1)))) eq
  push_cast at hn'
  rw [hn',ha,pow_add (p:ZMod (p^(t+1))) a a,hv']; ring

/-- Chinese remaindering the local condition gives necessity at every
odd modulus, without assuming that the order is coprime to it. -/
theorem square_of_odd_modulus {m n : ℕ} (hm : Odd m) (hn : Odd n)
    (H : HadamardModular.HasMH m n) : IsSquare (n:ZMod m) := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => simp at hm
  | prime_pow p e hp =>
    let : Fact p.Prime := ⟨hp⟩
    cases e with
    | zero => rw [pow_zero]; exact ⟨0, Subsingleton.elim ..⟩
    | succ e =>
      have hop : Odd p := by
        rw [pow_succ] at hm
        exact (Nat.odd_mul.mp hm).2
      exact square_of_odd _ hop hn H
  | coprime a b _ _ hcop ia ib =>
    have reduce (d : ℕ) (hd : d∣a*b) : HadamardModular.HasMH d n := by
      obtain ⟨M,sign,gram⟩ := (HadamardModular.hasMH_iff_integer ..).mp H
      exact (HadamardModular.hasMH_iff_integer ..).mpr
        ⟨M,sign,fun i j => (gram i j).of_dvd (by exact_mod_cast hd)⟩
    obtain ⟨x,hx⟩ := ia (Nat.odd_mul.mp hm).1 (reduce _ (dvd_mul_right _ _))
    obtain ⟨y,hy⟩ := ib (Nat.odd_mul.mp hm).2 (reduce _ (dvd_mul_left _ _))
    let e := ZMod.chineseRemainder hcop
    refine ⟨e.symm (x,y), e.injective ?_⟩
    rw [map_natCast,map_mul,e.apply_symm_apply]
    exact Prod.ext hx hy

#print axioms square_of_odd_modulus
#print axioms singular_unit
#print axioms square_of_odd
end HadamardSingularDet
