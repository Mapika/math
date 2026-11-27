import Unsolved.Papers.HadamardOddValuation

/-!
# Valuations and independent square signs at primes three modulo four

At each prime power dividing the modulus, a nonzero residue of even
valuation is a square times an involution if the prime is three modulo
four. The choices combine over a composite modulus. The converse obstruction
for twice-odd Hadamard orders follows from the self-dual middle code.
-/
namespace HadamardLocalSigns
open HadamardModular

/-- A residue is a square after choosing a sign separately at each prime power. -/
def SignedSquare (m n : ℕ) : Prop :=
  ∃ c x : ZMod m, c^2=1 ∧ (n:ZMod m)=c*x^2

/-- Every nonzero local residue must have even valuation below the modulus exponent. -/
def EvenValuations (m n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ e : ℕ, p^e∣m → p^e∣n ∨ Even (n.factorization p)

theorem necessary {m n : ℕ} (primes : ∀ p : ℕ, p.Prime → p∣m → p%4=3)
    (hn : n%4=2) (H : HasMH m n) : EvenValuations m n := by
  intro p hp e he
  by_cases div : p^e∣n
  · exact Or.inl div
  right
  have hn0 : n≠0 := by omega
  have lt : n.factorization p < e := by
    by_contra! le
    exact div ((hp.pow_dvd_iff_le_factorization hn0).mpr le)
  rcases Nat.even_or_odd (n.factorization p) with ev|⟨k,hk⟩
  · exact ev
  let : Fact p.Prime := ⟨hp⟩
  have pm := (dvd_pow_self p (by omega : e≠0)).trans he
  have d1 := (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega : 2*k+1≤n.factorization p)
  have d2 : ¬p^(2*k+2)∣n := fun h => (by omega : ¬2*k+2≤n.factorization p)
    ((hp.pow_dvd_iff_le_factorization hn0).mp h)
  have h4 := HadamardOddValuation.four_dvd_order (primes p hp pm)
    ((pow_dvd_pow p (by omega : 2*k+2≤e)).trans he) d1 d2 H
  omega

private theorem unit_signed {p : ℕ} (hp : p.Prime) (hp4 : p%4=3) (e : ℕ)
    (u : (ZMod (p^(e+1)))ˣ) :
    ∃ c x : ZMod (p^(e+1)), c^2=1 ∧ (u:ZMod (p^(e+1)))=c*x^2 := by
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  let k := ((p-1)/2)*(p^e)
  have tot : (p^(e+1)).totient=2*k := by
    rw [Nat.totient_prime_pow_succ hp]
    dsimp [k]
    have he : p-1=2*((p-1)/2) := by omega
    nth_rw 1 [he]
    ring
  have oddk : Odd k := (Nat.odd_iff.mpr (by omega : ((p-1)/2)%2=1)).mul (op.pow (n:=e))
  obtain ⟨j,hj⟩ := oddk
  let R := ZMod (p^(e+1))
  let y : R := u
  have period : y^(2*k)=1 := by
    have eq := congrArg Units.val (ZMod.pow_totient u)
    simpa only [tot,Units.val_pow_eq_pow_val,Units.val_one,y,R] using eq
  refine ⟨y^k,y^(j+1),?_,?_⟩
  · rw [← pow_mul,mul_comm k 2,period]
  · change y=y^k*(y^(j+1))^2
    rw [← pow_mul,← pow_add,show k+(j+1)*2=2*k+1 by omega,pow_succ,period,one_mul]

private theorem local_square {p n : ℕ} (hp : p.Prime) (hp4 : p%4=3) (e : ℕ)
    (h : p^(e+1)∣n ∨ Even (n.factorization p)) : SignedSquare (p^(e+1)) n := by
  by_cases full : p^(e+1)∣n
  · exact ⟨1,0,by simp,by simp [(ZMod.natCast_eq_zero_iff ..).mpr full]⟩
  have hn : n≠0 := fun eq => full (eq ▸ dvd_zero _)
  obtain ⟨s,v,hv,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have v0 : v≠0 := fun zero => hn (by simpa [zero] using eq)
  have fac : n.factorization p=s := by
    rw [eq,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) v0,Finsupp.add_apply,
      Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd hv,add_zero]
  obtain ⟨a,ha⟩ := fac ▸ h.resolve_left full
  have uv := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega : 0<e+1)).mpr hv
  obtain ⟨c,x,cc,hx⟩ := unit_signed hp hp4 e uv.unit
  rw [uv.unit_spec] at hx
  refine ⟨c,(p:ZMod (p^(e+1)))^a*x,cc,?_⟩
  rw [eq,ha,Nat.cast_mul,Nat.cast_pow,pow_add (p:ZMod (p^(e+1))) a a,hx]
  ring

theorem signed_of_valuations {m n : ℕ} (hm : Odd m)
    (primes : ∀ p : ℕ, p.Prime → p∣m → p%4=3) (val : EvenValuations m n) : SignedSquare m n := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => simp at hm
  | prime_pow p e hp =>
    cases e with
    | zero => rw [pow_zero]; exact ⟨1,0,by simp,Subsingleton.elim ..⟩
    | succ e =>
      exact local_square hp (primes p hp (dvd_pow_self p (by omega))) e (val p hp _ dvd_rfl)
  | coprime a b _ _ cop ia ib =>
    have restrict (d : ℕ) (hd : d∣a*b) : EvenValuations d n :=
      fun p hp e he => val p hp e (he.trans hd)
    have da := dvd_mul_right a b
    have db := dvd_mul_left b a
    obtain ⟨u,x,uu,hx⟩ := ia (Nat.odd_mul.mp hm).1 (fun p hp d => primes p hp (d.trans da)) (restrict a da)
    obtain ⟨v,y,vv,hy⟩ := ib (Nat.odd_mul.mp hm).2 (fun p hp d => primes p hp (d.trans db)) (restrict b db)
    let f := ZMod.chineseRemainder cop
    refine ⟨f.symm (u,v),f.symm (x,y),f.injective ?_,f.injective ?_⟩
    · rw [map_pow,map_one,f.apply_symm_apply]
      exact Prod.ext uu vv
    · rw [map_natCast,map_mul,map_pow,f.apply_symm_apply,f.apply_symm_apply]
      exact Prod.ext hx hy

#print axioms necessary
#print axioms signed_of_valuations
end HadamardLocalSigns
