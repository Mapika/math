import Unsolved.Papers.HadamardSingularSquareSeed
import Unsolved.Papers.HadamardPrimePowerLift
import Unsolved.Papers.HadamardGoethalsSeidel

/-!
# Changing the parity of the order of a two-block Hadamard matrix

An ordinary pair of diagonal/off-diagonal blocks for a two-element
outer index works modulo m on an outer index of size q whenever q=2
modulo m. An order-20 pair gives twice-odd seeds of order 20 modulo
every odd m and, by tensoring, the square multiples of this residue.
-/

namespace HadamardOddInflation
open HadamardModular Finset

private theorem outer_sum {m q : ℕ} (hq : (q:ZMod m)=2) (x z : Fin q) (a b c d : ZMod m) :
    (∑ y : Fin q, (if y=x then a else b)*(if y=z then c else d)) =
      if x=z then a*c+b*d else a*d+b*c := by
  classical
  have w (a b : ZMod m) (x y : Fin q) :
      (if y=x then a else b) = b + (if y=x then a-b else 0) := by split <;> ring
  simp_rw [w a b x, w c d z, add_mul, mul_add, mul_ite, ite_mul]
  by_cases h : x=z
  · subst z
    simp [Finset.sum_add_distrib, hq, nsmul_eq_mul]
    ring
  · simp [Finset.sum_add_distrib, hq, nsmul_eq_mul,h,Ne.symm h]
    ring

/-- Inflate an ordinary Hadamard block matrix [[A,B],[B,A]] by changing
the outer index set to size q. The diagonal blocks remain A and every
off-diagonal block is B. -/
theorem inflate {m q k : ℕ} (A B : Matrix (Fin k) (Fin k) ℤ)
    (hA : ∀ i j, A i j=1 ∨ A i j= -1) (hB : ∀ i j, B i j=1 ∨ B i j= -1)
    (same : ∀ i j, i≠j → ∑ l, (A i l*A j l+B i l*B j l)=0)
    (cross : ∀ i j, ∑ l, (A i l*B j l+B i l*A j l)=0)
    (hq : (q:ZMod m)=2) : HasMH m (k*q) := by
  classical
  let H : Matrix (Fin k × Fin q) (Fin k × Fin q) (ZMod m) :=
    fun i j => if j.2=i.2 then (A i.1 j.1 : ZMod m) else B i.1 j.1
  have valid : IsMH H := by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩
      by_cases e : y=x
      · rcases hA i j with h|h <;> simp [H,e,h]
      · rcases hB i j with h|h <;> simp [H,e,h]
    · rintro ⟨i,x⟩ ⟨j,z⟩ hne
      rw [Fintype.sum_prod_type]
      simp only [H,outer_sum hq]
      by_cases e : x=z
      · have hij : i≠j := fun hij => hne (Prod.ext hij e)
        simpa only [if_pos e, Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_zero] using
          congrArg (fun t : ℤ => (t:ZMod m)) (same i j hij)
      · simpa only [if_neg e, Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_zero] using
          congrArg (fun t : ℤ => (t:ZMod m)) (cross i j)
  simpa using hasMH_of_fintype valid

open HadamardGoethalsSeidel

/-- Replace the nonzero outer slice of a binary-index word by all nonzero
outer slices on a larger group. -/
def expand {G : Type*} {q m : ℕ} [NeZero q] (f : G × Fin 2 → ZMod m)
    (x : G × Fin q) : ZMod m := f (x.1, if x.2=0 then 0 else 1)

theorem corr_expand {G : Type*} [AddCommGroup G] [Fintype G] {q m : ℕ} [NeZero q]
    (hq : (q:ZMod m)=2) (f : G × Fin 2 → ZMod m) (s : G × Fin q) :
    corr (expand f) (expand f) s = corr f f (s.1,if s.2=0 then 0 else 1) := by
  classical
  simp only [corr,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fin.sum_univ_two]
  simp only [expand,Prod.mk_add_mk,Prod.fst_add,Prod.snd_add,zero_add]
  have lift (z : G) (P : Prop) [Decidable P] :
      f (z,if P then 0 else 1) = if P then f (z,0) else f (z,1) := by
    by_cases h : P <;> simp [h]
  simp_rw [lift]
  simp_rw [add_eq_zero_iff_eq_neg]
  rw [outer_sum hq]
  by_cases h : s.2=0
  · simp [h]
  · simp [h, show (1:Fin 2)+1=0 by decide]

/-- Every complementary pair on a group with a C₂ factor inflates when
q equals 2 modulo the modulus. -/
theorem expand_pair {G : Type*} [AddCommGroup G] [Fintype G] {q m : ℕ} [NeZero q]
    (hq : (q:ZMod m)=2) (a b : G × Fin 2 → ZMod m) (ha : IsSign a) (hb : IsSign b)
    (hc : ∀ s, s≠0 → corr a a s + corr b b s=0) :
    ∃ a b : G × Fin q → ZMod m, IsSign a ∧ IsSign b ∧
      ∀ s, s≠0 → corr a a s+corr b b s=0 := by
  refine ⟨expand a,expand b,fun x => ha _,fun x => hb _,?_⟩
  intro s hs
  rw [corr_expand hq,corr_expand hq]
  apply hc
  intro he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  by_cases h : s.2=0
  · exact hs (Prod.ext h₁ h)
  · simp [h] at h₂

private def stripe (word diag : Bool) (s : ℕ) : ℤ :=
  if word then
    if diag then (if s=1 ∨ s=3 then -1 else 1) else (if s=4 then 1 else -1)
  else
    if diag then (if s=4 then -1 else 1) else (if s=2 ∨ s=3 then -1 else 1)

private def sourceWord (word : Bool) (x : Fin 5 × Fin 2) : ℤ :=
  stripe word (decide (x.2=0)) x.1.val

/-- The complementary pair itself on a five-row strip of arbitrary width. -/
theorem stripe_pair {m q : ℕ} [NeZero q] (hq : (q:ZMod m)=2) :
    ∃ a b : Fin 5 × Fin q → ZMod m, IsSign a ∧ IsSign b ∧
      ∀ s, s≠0 → corr a a s+corr b b s=0 := by
  have signs : ∀ w x, sourceWord w x=1 ∨ sourceWord w x= -1 := by decide +kernel
  have complete : ∀ s : Fin 5 × Fin 2, s ≠ 0 →
      (∑ i, sourceWord false i * sourceWord false (i+s)) +
      (∑ i, sourceWord true i * sourceWord true (i+s)) = 0 := by decide +kernel
  let f (w : Bool) (x : Fin 5 × Fin 2) : ZMod m := sourceWord w x
  have hf (w) : IsSign (f w) := fun x => by
    rcases signs w x with h|h <;> simp [f,h]
  apply expand_pair hq _ _ (hf false) (hf true)
  intro s hs
  simpa only [corr,f,Int.cast_sum,Int.cast_add,Int.cast_mul,Int.cast_zero] using
    congrArg (fun t : ℤ => (t:ZMod m)) (complete s hs)

/-- The integer blocks of the ordinary example at q=2. -/
private def block (diag : Bool) (i j : Fin 10) : ℤ :=
  if (i.val < 5) = (j.val < 5) then stripe false diag ((i.val+j.val)%5)
  else
    let v := stripe true diag ((i.val + (5-j.val%5))%5)
    if i.val<5 then v else -v

/-- The stripes give order 10q as soon as q=2 modulo the target modulus. -/
theorem order_ten_mul {m q : ℕ} (hq : (q:ZMod m)=2) : HasMH m (10*q) :=
  inflate (block true) (block false) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hq

/-- One common threshold for the twice-odd square multiples of 20 modulo m
that have unit predecessor. -/
theorem eventually_twenty_squares {m : ℕ} (hm : Odd m) :
    ∃ B : ℕ, ∀ n, B≤n → n%4=2 → IsUnit ((n:ZMod m)-1) →
      (∃ x : ZMod m, (n:ZMod m)=20*(x*x)) → HasMH m n := by
  obtain ⟨B,propagate⟩ := HadamardOddUnitPropagation.uniform_seed_threshold hm
  refine ⟨B,?_⟩
  rintro n hn h4 hu ⟨x,hx⟩
  apply propagate n hn hu
  have hmpos : 0<m := by obtain ⟨j,hj⟩ := hm; omega
  let : NeZero m := ⟨hmpos.ne'⟩
  obtain ⟨t,ht,htx,HT⟩ := HadamardSingularSquareSeed.root_seed hm x.val
  rw [ZMod.natCast_zmod_val] at htx
  have hq : ((m+2:ℕ):ZMod m)=2 := by simp
  have oddseed := order_ten_mul hq
  refine ⟨(10*(m+2))*(t*t), ?_, tensor oddseed HT⟩
  have hc : Nat.Coprime 4 m := (Nat.coprime_two_left.mpr hm).pow_left 2
  apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
  constructor
  · obtain ⟨j,hj⟩ := ht
    obtain ⟨l,hl⟩ := hm
    change ((10*(m+2))*(t*t))%4=n%4
    rw [Nat.mul_mod, Nat.mul_mod t, h4]
    have alt : t%4=1 ∨ t%4=3 := by omega
    rcases alt with hh|hh <;> rw [hh] <;> omega
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [ZMod.natCast_self,zero_add,htx,hx]
    ring

/-- At every fixed positive power of five this covers twice-odd orders with
odd five-adic valuation and unit-square cofactor. -/
theorem five_power {e : ℕ} (he : 0<e) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → n%4=2 → ∀ s c : ℕ, n=5^(2*s+1)*c →
      ¬5∣c → IsSquare (c:ZMod 5) → HasMH (5^e) n := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let m : ℕ := 5^(e+1)
  have hodd : Odd m := (by decide : Odd 5).pow
  obtain ⟨B,hB⟩ := eventually_twenty_squares hodd
  refine ⟨B,?_⟩
  intro n hn hr s c heq hc hs
  have hzero : (n:ZMod 5)=0 := (ZMod.natCast_eq_zero_iff n 5).mpr (by
    rw [heq,pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have hu := (HadamardPrimePowerLift.unit_iff (p:=5) e ((n:ZMod m)-1)).mpr
    (by simp [hzero])
  apply hB n hn hr hu
  have hc0 : (c:ZMod 5)≠0 := fun h => hc ((ZMod.natCast_eq_zero_iff ..).mp h)
  have hcu := (HadamardPrimePowerLift.unit_iff (p:=5) e (c:ZMod m)).mpr
    (by simpa only [map_natCast] using hc0)
  obtain ⟨v,hv⟩ := HadamardPrimePowerLift.square_lift (p:=5) e
    (by decide : Odd 5) hcu.unit (by simpa only [hcu.unit_spec,map_natCast] using hs)
  have hc2 : (c:ZMod m)=(v:ZMod m)^2 :=
    hcu.unit_spec ▸ (show (hcu.unit:ZMod m)=(v:ZMod m)^2 from congrArg Units.val hv)
  have h2 : IsUnit (2:ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr
    (Nat.coprime_two_left.mpr hodd)
  let x := (5:ZMod m)^s * (v:ZMod m) * (↑h2.unit⁻¹:ZMod m)
  have hroot : (2:ZMod m)*x = (5:ZMod m)^s * (v:ZMod m) := by
    calc
      _ = ((5:ZMod m)^s * v) * ((h2.unit:ZMod m)*(↑h2.unit⁻¹:ZMod m)) := by
        rw [h2.unit_spec]; dsimp [x]; ring
      _ = _ := by rw [h2.unit.mul_inv,mul_one]
  refine ⟨x,?_⟩
  rw [show 20*(x*x)=5*(2*x)^2 by ring,hroot,heq]
  push_cast
  rw [hc2,pow_succ,show 2*s=s*2 by omega,pow_mul]
  ring

#print axioms stripe_pair
#print axioms expand_pair
#print axioms five_power
#print axioms inflate
#print axioms order_ten_mul
#print axioms eventually_twenty_squares
end HadamardOddInflation
