import Unsolved.Papers.HadamardOneFiveModEight
import Unsolved.Papers.HadamardTwoSeedSpectrum

/-!
# Two order multipliers at a distinguished prime power

An odd multiplier with nonsquare unit residue and multipliers representing
twice each valuation-one unit cofactor suffice to treat every valuation
at p. Independent signed squares in the coprime complement give the
remaining local conditions for twice-odd orders.
-/

namespace HadamardMixedSingularSpectrum
open HadamardModular HadamardLocalSigns HadamardPrimePowerLift

private abbrev Multiplier (m v : ℕ) : Prop :=
  ∀ n : ℕ, Even n → HasMH m n → HasMH m (v*n)

private theorem lift_ratio {p e d v : ℕ} [Fact p.Prime] (hp : Odd p)
    (hd : ¬p∣d) (hv : ¬p∣v) (sq : IsSquare ((d:ZMod p)/(v:ZMod p))) :
    ∃ x : ZMod (p^(e+1)), (d:ZMod (p^(e+1)))=v*x^2 := by
  let P := p^(e+1)
  have unit (k : ℕ) (hk : ¬p∣k) : IsUnit (k:ZMod P) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by omega : 0<e+1)).mpr hk
  let du := (unit d hd).unit
  let vu := (unit v hv).unit
  have dv : (du:ZMod P)=d := IsUnit.unit_spec _
  have vv : (vu:ZMod P)=v := IsUnit.unit_spec _
  have rd : red (p:=p) e (↑(du/vu):ZMod P)=(d:ZMod p)/(v:ZMod p) := by
    change red e ((du:ZMod P)*(↑vu⁻¹:ZMod P))=_
    rw [map_mul,map_units_inv,dv,vv,map_natCast,map_natCast,div_eq_mul_inv]
  obtain ⟨x,hx⟩ := square_lift e hp (du/vu) (rd ▸ sq)
  have eq := congrArg Units.val ((div_eq_iff_eq_mul).mp hx)
  change (du:ZMod P)=(x:ZMod P)^2*(vu:ZMod P) at eq
  exact ⟨x,by simpa only [dv,vv,mul_comm] using eq⟩

private theorem inv_two {m : ℕ} (hm : Odd m) : ∃ x : ZMod m, 2*x=1 := by
  have hu := (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm)
  have eq : (hu.unit:ZMod m)=2 := hu.unit_spec
  exact ⟨↑hu.unit⁻¹,eq ▸ hu.unit.mul_inv⟩

/-- The identity and a nonsquare multiplier fill both possible unit
square classes relative to the coefficient k. -/
private theorem unit_class {p Q e d k : ℕ} [Fact p.Prime] (hp : Odd p)
    (hd : ¬p∣d) (hk : ¬p∣k)
    (units : ∃ v : ℕ, Odd v ∧ ¬IsSquare (v:ZMod p) ∧ v.Coprime Q ∧
      Multiplier (p^(e+1)*Q) v) :
    ∃ a : ℕ, Odd a ∧ a.Coprime Q ∧ Multiplier (p^(e+1)*Q) a ∧
      ∃ x : ZMod (p^(e+1)), (d:ZMod (p^(e+1)))=k*a*x^2 := by
  obtain ⟨v,vo,ns,vc,act⟩ := units
  have nz (t : ℕ) (ht : ¬p∣t) : (t:ZMod p)≠0 := fun h => ht ((ZMod.natCast_eq_zero_iff ..).mp h)
  rcases HadamardTwoSeedSpectrum.square_ratio (nz k hk) ns (nz d hd) with sq|sq
  · obtain ⟨x,hx⟩ := lift_ratio (e:=e) hp hd hk sq
    exact ⟨1,odd_one,Nat.coprime_one_left Q,fun _ _ H => by simpa using H,x,by simpa using hx⟩
  · have hv : ¬p∣v := fun h => ns ((ZMod.natCast_eq_zero_iff ..).mpr h ▸ IsSquare.zero)
    have nkv : ¬p∣k*v := fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hk hv
    obtain ⟨x,hx⟩ := lift_ratio (e:=e) hp hd nkv (by simpa using sq)
    exact ⟨v,vo,vc,act,x,by simpa using hx⟩

private theorem choose_multiplier {p Q e n : ℕ} [Fact p.Prime] (hp : Odd p) (hn : n≠0)
    (units : ∃ v : ℕ, Odd v ∧ ¬IsSquare (v:ZMod p) ∧ v.Coprime Q ∧
      Multiplier (p^(e+1)*Q) v)
    (sing : ∃ v k : ℕ, Odd v ∧ ¬p∣k ∧ (v:ZMod (p^(e+1)))=p*k ∧
      v.Coprime Q ∧ Multiplier (p^(e+1)*Q) v) :
    ∃ v : ℕ, Odd v ∧ v.Coprime Q ∧ Multiplier (p^(e+1)*Q) v ∧
      ∃ x : ZMod (p^(e+1)), (n:ZMod (p^(e+1)))=v*x^2 := by
  have pp := (Fact.out : p.Prime)
  obtain ⟨j,d,hd,eqn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p pp.ne_one
  rcases Nat.even_or_odd j with ⟨l,hl⟩|⟨l,hl⟩
  · obtain ⟨a,ao,ac,act,x,hx⟩ := unit_class hp hd pp.not_dvd_one units
    refine ⟨a,ao,ac,act,(p:ZMod (p^(e+1)))^l*x,?_⟩
    rw [eqn,hl]; push_cast; rw [hx,pow_add (p:ZMod (p^(e+1))) l l]; push_cast; ring
  · obtain ⟨v,k,vo,hk,vk,vc,actv⟩ := sing
    obtain ⟨a,ao,ac,acta,x,hx⟩ := unit_class hp hd hk units
    refine ⟨v*a,vo.mul ao,vc.mul_left ac,?_,(p:ZMod (p^(e+1)))^l*x,?_⟩
    · intro t ht H
      simpa only [Nat.mul_assoc] using actv (a*t) (ht.mul_left a) (acta t ht H)
    · rw [eqn,hl]; push_cast; rw [vk,hx]
      rw [pow_succ (p:ZMod (p^(e+1))) (2*l),show 2*l=l+l by omega,pow_add (p:ZMod (p^(e+1))) l l]
      ring

private theorem occupied {p Q e n : ℕ} [Fact p.Prime] (hp : Odd p) (hQ : Odd Q)
    (cop : p.Coprime Q) (primes : ∀ q : ℕ, q.Prime → q∣Q → q%4=3)
    (two : n%4=2) (hv : EvenValuations Q n)
    {v : ℕ} (vo : Odd v) (vc : v.Coprime Q) (act : Multiplier (p^(e+1)*Q) v)
    {xP : ZMod (p^(e+1))} (hx : (n:ZMod (p^(e+1)))=v*xP^2) :
    ∃ t : ℕ, t≡n [MOD 4*(p^(e+1)*Q)] ∧ HasMH (p^(e+1)*Q) t := by
  let P := p^(e+1)
  let m := P*Q
  have hm : Odd m := hp.pow.mul hQ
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
  let f := ZMod.chineseRemainder (cop.pow_left (e+1))
  let c : ZMod m := f.symm ((1:ZMod P),cQ)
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

/-- The distinguished prime has unrestricted valuation at twice-odd orders. -/
theorem spectrum_two_multipliers {p Q e : ℕ} [Fact p.Prime] (hp : Odd p) (hQ : Odd Q)
    (cop : p.Coprime Q) (primes : ∀ q : ℕ, q.Prime → q∣Q → q%4=3)
    (units : ∃ v : ℕ, Odd v ∧ ¬IsSquare (v:ZMod p) ∧ v.Coprime Q ∧
      ∀ n : ℕ, Even n → HasMH (p^(e+1)*Q) n → HasMH (p^(e+1)*Q) (v*n))
    (sing : ∃ v k : ℕ, Odd v ∧ ¬p∣k ∧ (v:ZMod (p^(e+1)))=p*k ∧ v.Coprime Q ∧
      ∀ n : ℕ, Even n → HasMH (p^(e+1)*Q) n → HasMH (p^(e+1)*Q) (v*n)) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH (p^(e+1)*Q) n ↔
      4∣n ∨ (Even n ∧ EvenValuations Q n) ∨ (Odd n ∧ IsSquare (n:ZMod (p^(e+1)*Q)))) := by
  let P := p^(e+1)
  let m := P*Q
  have hm : Odd m := hp.pow.mul hQ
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
        (by exact_mod_cast dvd_mul_left Q P)⟩
      exact necessary primes two HQ
    · intro hv
      obtain ⟨v,vo,vc,act,x,hx⟩ := choose_multiplier hp (by omega : n≠0) units sing
      exact (hE n (by omega)).mpr (occupied hp hQ cop primes two hv vo vc act hx)
  · simpa only [n4,false_or,Nat.not_even_iff_odd.mpr od,false_and,od,true_and] using hO n (by omega) od

/-- The distinguished prime has unrestricted valuation at twice-odd orders. -/
theorem spectrum {p Q e : ℕ} [Fact p.Prime] (hp : Odd p) (hQ : Odd Q)
    (cop : p.Coprime Q) (primes : ∀ q : ℕ, q.Prime → q∣Q → q%4=3)
    (units : ∃ v : ℕ, Odd v ∧ ¬IsSquare (v:ZMod p) ∧ v.Coprime Q ∧
      ∀ n : ℕ, Even n → HasMH (p^(e+1)*Q) n → HasMH (p^(e+1)*Q) (v*n))
    (sing : ∀ k : ℕ, ¬p∣k → ∃ v : ℕ, Odd v ∧ (v:ZMod (p^(e+1)))=2*p*k ∧
      (v:ZMod Q)=4 ∧ ∀ n : ℕ, Even n → HasMH (p^(e+1)*Q) n → HasMH (p^(e+1)*Q) (v*n)) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH (p^(e+1)*Q) n ↔
      4∣n ∨ (Even n ∧ EvenValuations Q n) ∨ (Odd n ∧ IsSquare (n:ZMod (p^(e+1)*Q)))) := by
  apply spectrum_two_multipliers hp hQ cop primes units
  have pp := (Fact.out : p.Prime)
  obtain ⟨v,vo,vr,vq,act⟩ := sing 1 pp.not_dvd_one
  have np2 : ¬p∣2 := fun h => hp.not_two_dvd_nat
    (((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h).symm ▸ dvd_refl 2)
  have u2 : IsUnit (2:ZMod Q) := (ZMod.isUnit_iff_coprime 2 Q).mpr (Nat.coprime_two_left.mpr hQ)
  have vc := (ZMod.isUnit_iff_coprime v Q).mp (vq ▸ (show IsUnit (4:ZMod Q) by
    simpa only [show (4:ZMod Q)=2^2 by norm_num] using u2.pow 2))
  exact ⟨v,2,vo,np2,by simpa [mul_comm] using vr,vc,act⟩

#print axioms spectrum_two_multipliers
#print axioms spectrum
end HadamardMixedSingularSpectrum
