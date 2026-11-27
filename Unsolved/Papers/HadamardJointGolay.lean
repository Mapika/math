import Unsolved.Papers.HadamardGolayMixedSpectrum

/-!
# Simultaneous quadratic classes at several prime powers

At several coprime prime powers the singular factors are handled one prime
at a time. A common order multiplier must correct the unit square classes
at all those primes simultaneously. The remaining prime factors can be any
three modulo four.
-/

namespace HadamardJointGolay
open HadamardModular HadamardLocalSigns HadamardGolayMixedMultiplier

/-- A realizable scalar modulo K, up to a square, with a multiplier coprime to Q. -/
def Covered (K Q n : ℕ) : Prop :=
  ∃ v : ℕ, Odd v ∧ v.Coprime Q ∧
    (∀ t : ℕ, Even t → HasMH (K*Q) t → HasMH (K*Q) (v*t)) ∧
    ∃ x : ZMod K, (n:ZMod K)=v*x^2

theorem one (K Q : ℕ) : Covered K Q 1 :=
  ⟨1,odd_one,Nat.coprime_one_left _,fun _ _ H => by simpa using H,1,by simp⟩

theorem mul {K Q a b : ℕ} (ha : Covered K Q a) (hb : Covered K Q b) :
    Covered K Q (a*b) := by
  obtain ⟨u,uo,uc,actu,x,hx⟩ := ha
  obtain ⟨v,vo,vc,actv,y,hy⟩ := hb
  refine ⟨u*v,uo.mul vo,uc.mul_left vc,fun t ht H => ?_,x*y,?_⟩
  · simpa only [Nat.mul_assoc] using actu (v*t) (ht.mul_left v) (actv t ht H)
  · push_cast; rw [hx,hy]; ring

theorem times_square {K Q a b : ℕ} (ha : Covered K Q a)
    (x : ZMod K) (hx : (b:ZMod K)=a*x^2) : Covered K Q b := by
  obtain ⟨u,uo,uc,act,y,hy⟩ := ha
  exact ⟨u,uo,uc,act,y*x,by rw [hx,hy]; ring⟩

private theorem inv_two {m : ℕ} (hm : Odd m) : ∃ x : ZMod m, 2*x=1 := by
  have hu := (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm)
  have eq : (hu.unit:ZMod m)=2 := hu.unit_spec
  exact ⟨↑hu.unit⁻¹,eq ▸ hu.unit.mul_inv⟩

theorem two {K Q : ℕ} (hk : Odd K) (hq : Odd Q) : Covered K Q 2 := by
  have hm := hk.mul hq
  refine ⟨K*Q+2,hm.add_even (by decide : Even 2),?_,
    (fun _ ht H => HadamardPhaseMultiplication.identity_multiplier ht H),1,by simp⟩
  simpa using Nat.coprime_two_left.mpr hq

/-- The two successive factors r(m+2) and m+2 give 4r modulo m. -/
theorem of_pair {K Q r : ℕ} (hk : Odd K) (hq : Odd Q) (hr : Odd r)
    (rc : r.Coprime Q) (pair : HasPair r) : Covered K Q r := by
  let m := K*Q
  have hm : Odd m := hk.mul hq
  have odd := hm.add_even (by decide : Even 2)
  have cop : (m+2).Coprime Q := by simpa [m] using Nat.coprime_two_left.mpr hq
  obtain ⟨i,hi⟩ := inv_two hk
  refine ⟨(r*(m+2))*(m+2),(hr.mul odd).mul odd,(rc.mul_left cop).mul_left cop,?_,i,?_⟩
  · intro t ht H
    simpa only [Nat.mul_assoc] using multiplier hm hr pair _ (ht.mul_left (m+2))
      (HadamardPhaseMultiplication.identity_multiplier ht H)
  · push_cast
    have hm0 : (m:ZMod K)=0 := by simp [m]
    rw [hm0,zero_add]
    calc _ = (r:ZMod K)*(2*i)^2 := by rw [hi]; ring
         _ = _ := by ring

private theorem occupied {K Q n : ℕ} (hk : Odd K) (hQ : Odd Q) (cop : K.Coprime Q)
    (primes : ∀ q : ℕ, q.Prime → q∣Q → q%4=3)
    (two : n%4=2) (hv : EvenValuations Q n) (hc : Covered K Q n) :
    ∃ t : ℕ, t ≡ n [MOD 4*(K*Q)] ∧ HasMH (K*Q) t := by
  obtain ⟨v,vo,vc,act,xP,hx⟩ := hc
  let m := K*Q
  have hm : Odd m := hk.mul hQ
  have vn : v≠0 := by obtain ⟨k,h⟩ := vo; omega
  have val : EvenValuations Q (v*n) := by
    intro q prime j h
    rcases hv q prime j h with full|ev
    · exact Or.inl (full.trans (dvd_mul_left n v))
    by_cases hj : j=0
    · exact Or.inl (by simp [hj])
    have qp := (dvd_pow_self q hj).trans h
    have nd : ¬q∣v := fun hq => (Nat.Prime.not_dvd_one prime) (vc ▸ Nat.dvd_gcd hq qp)
    right
    rwa [Nat.factorization_mul vn (by omega : n≠0),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nd,zero_add]
  obtain ⟨cQ,y,cc,hy⟩ := signed_of_valuations hQ primes val
  let vu := ((ZMod.isUnit_iff_coprime v Q).mpr vc).unit
  have vv : (vu:ZMod Q)=(v:ZMod Q) := IsUnit.unit_spec _
  have vi : (v:ZMod Q)*(↑vu⁻¹:ZMod Q)=1 := vv ▸ vu.mul_inv
  have loc : (n:ZMod Q)=(v:ZMod Q)*cQ*(y*↑vu⁻¹)^2 := by
    push_cast at hy
    calc
      _ = ((v:ZMod Q)*n)*(↑vu⁻¹:ZMod Q) := by linear_combination -(n:ZMod Q)*vi
      _ = ((v:ZMod Q)*(↑vu⁻¹:ZMod Q))*(cQ*y^2*(↑vu⁻¹:ZMod Q)) := by rw [hy,vi,one_mul]
      _ = _ := by ring
  let f := ZMod.chineseRemainder cop
  let c : ZMod m := f.symm ((1:ZMod K),cQ)
  let x : ZMod m := f.symm (xP,y*↑vu⁻¹)
  have cc' : c^2=1 := by
    apply f.injective
    rw [map_pow,map_one,f.apply_symm_apply]
    exact Prod.ext (by simp) cc
  have res : (n:ZMod m)=v*c*x^2 := by
    apply f.injective
    rw [map_natCast,map_mul,map_mul,map_pow,f.apply_symm_apply,f.apply_symm_apply,map_natCast]
    exact Prod.ext (by simpa using hx) loc
  obtain ⟨s,s4,sr,HS⟩ := HadamardInvolutionSeed.seed hm c cc'
  have hs : Even s := Nat.even_iff.mpr (by omega)
  have vs4 : (v*s)%4=2 := by
    rw [Nat.mul_mod,s4]; obtain ⟨k,h⟩ := vo; omega
  obtain ⟨w,hw⟩ := inv_two hm
  apply HadamardCompositeEvenSpectrum.square_orbit hm two vs4 (act s hs HS) (x*w)
  push_cast
  rw [res,sr]
  calc
    _ = ((v:ZMod m)*c*x^2)*(2*w)^2 := by rw [hw]; ring
    _ = _ := by ring

/-- Prime factors of K need individual multipliers. A single common unit-class
criterion treats all primes outside K simultaneously. -/
theorem spectrum {K Q : ℕ} (hk : Odd K) (hQ : Odd Q) (cop : K.Coprime Q)
    (primes : ∀ q : ℕ, q.Prime → q∣Q → q%4=3)
    (sing : ∀ p : ℕ, p.Prime → p∣K → Covered K Q p)
    (units : ∀ a : ℕ, a.Coprime K → Covered K Q a) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH (K*Q) n ↔
      4∣n ∨ (Even n ∧ EvenValuations Q n) ∨ (Odd n ∧ IsSquare (n:ZMod (K*Q)))) := by
  have all (n : ℕ) : Covered K Q n := by
    induction n using Nat.recOnMul with
    | zero => exact times_square (one K Q) 0 (by simp)
    | one => exact one K Q
    | prime p hp =>
      by_cases h : p∣K
      · exact sing p hp h
      · exact units p (hp.coprime_iff_not_dvd.mpr h)
    | mul a b ha hb => exact mul ha hb
  let m := K*Q
  have hm : Odd m := hk.mul hQ
  obtain ⟨O,hO⟩ := HadamardCompositeOddSpectrum.spectrum hm
  obtain ⟨E,hE⟩ := HadamardOrderPeriod.occupied_classes hm
  obtain ⟨F,hF⟩ := HadamardOddPartAsymptotic.spectrum hm
  refine ⟨max O (max E F),fun n hn => ?_⟩
  by_cases n4 : 4∣n
  · obtain ⟨A,sg,gr⟩ := (hasMH_iff_integer ..).mp ((hF n (by omega)).mpr n4)
    exact ⟨fun _ => Or.inl n4,fun _ => (hasMH_iff_integer ..).mpr
      ⟨A,sg,fun i j => (gr i j).of_dvd (by exact_mod_cast dvd_mul_left m 4)⟩⟩
  rcases Nat.even_or_odd n with ev|od
  · have two : n%4=2 := by obtain ⟨k,hk⟩ := ev; omega
    simp only [n4,false_or,ev,true_and,Nat.not_odd_iff_even.mpr ev,false_and,or_false]
    constructor
    · intro H
      obtain ⟨A,sg,gr⟩ := (hasMH_iff_integer ..).mp H
      have HQ : HasMH Q n := (hasMH_iff_integer ..).mpr ⟨A,sg,fun i j => (gr i j).of_dvd
        (by exact_mod_cast dvd_mul_left Q K)⟩
      exact necessary primes two HQ
    · intro hv
      exact (hE n (by omega)).mpr (occupied hk hQ cop primes two hv (all n))
  · simpa only [n4,false_or,Nat.not_even_iff_odd.mpr od,false_and,od,true_and] using hO n (by omega) od


#print axioms spectrum
end HadamardJointGolay
