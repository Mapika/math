import Unsolved.Papers.HadamardAbelianProduct
import Unsolved.Papers.HadamardPaleyDevelopedConference
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Four developed blocks in each direction for the two Paley constructions

The four-circulant Paley-I formulation at primes three modulo eight and
Turyn's Paley-II Williamson construction are known. See the comparison at
https://generalised.si/research/hadamard-matrices . Here both follow from the
same action of the odd part of a nonsplit torus on the projective line.
-/

namespace HadamardPaleyFourBlocks
open HadamardConferenceBlock HadamardModular HadamardAbelianProduct

private theorem orbitChart {X A : Type} [Fintype X] [Fintype A] [AddCommGroup A]
    (act : A → X → X) (zero : ∀ x, act 0 x=x)
    (add : ∀ s t x, act t (act s x)=act (s+t) x)
    (free : ∀ s x, act s x=x → s=0) :
    ∃ (I : Type) (_ : Fintype I) (E : I × A ≃ X),
      ∀ i s t, act t (E (i,s))=E (i,s+t) := by
  classical
  let orb (x : X) := Finset.univ.image (act · x)
  let I := {u : Finset X // u∈Finset.univ.image orb}
  have rep (i : I) : ∃ x,orb x=i.val := by
    simpa only [Finset.mem_image,Finset.mem_univ,true_and] using i.property
  choose r hr using rep
  have orbeq (x : X) (a : A) : orb (act a x)=orb x := by
    ext y
    simp only [orb,Finset.mem_image,Finset.mem_univ,true_and,add]
    constructor
    · rintro ⟨t,ht⟩; exact ⟨a+t,ht⟩
    · rintro ⟨t,ht⟩; exact ⟨t-a,by simpa using ht⟩
  let φ (p : I × A) := act p.2 (r p.1)
  have inject : Function.Injective φ := by
    rintro ⟨i,s⟩ ⟨j,t⟩ h
    change act s (r i)=act t (r j) at h
    have ij : i=j := Subtype.ext (by simpa only [orbeq,hr] using congrArg orb h)
    subst j
    have eq := congrArg (act (-t)) h
    simp only [add,add_neg_cancel,zero] at eq
    have st : s-t=0 := by simpa [sub_eq_add_neg] using free _ _ eq
    exact Prod.ext rfl (sub_eq_zero.mp st)
  have surj : Function.Surjective φ := by
    intro y
    let i : I := ⟨orb y,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hy : y∈orb y := Finset.mem_image.mpr ⟨0,Finset.mem_univ _,zero y⟩
    rw [show orb y=orb (r i) from (hr i).symm] at hy
    obtain ⟨t,_,eq⟩ := Finset.mem_image.mp hy
    exact ⟨(i,t),eq⟩
  exact ⟨I,inferInstance,Equiv.ofBijective φ ⟨inject,surj⟩,fun i s t => add s t (r i)⟩

variable {p b e : ℕ} [Fact p.Prime] [NeZero b]
private abbrev F (p : ℕ) := ZMod p
private abbrev K {p : ℕ} (a : F p) := QuadraticAlgebra (F p) a 0

private theorem trivial_scalar (hb : Odd b) (hp : p+1=e*b) (x : F p)
    (h : x^b=1) : x=1 := by
  have bp := NeZero.pos b
  have nz : x≠0 := by rintro rfl; simp [Nat.ne_of_gt bp] at h
  have ppos := (Fact.out : Nat.Prime p).pos
  have h₂ : x^2=1 := by
    have eq : x^(p+1)=1 := by rw [hp,Nat.mul_comm,pow_mul,h,one_pow]
    rw [show p+1=(p-1)+2 by omega,pow_add,ZMod.pow_card_sub_one_eq_one nz,one_mul] at eq
    exact eq
  obtain ⟨n,hn⟩ := hb
  rw [hn,pow_succ,pow_mul,h₂,one_pow,one_mul] at h
  exact h

private def det {a : F p} (u v : K a) : F p := u.re*v.im-u.im*v.re
private def base (a : F p) : Option (F p) → K a
  | none => ⟨1,0⟩
  | some x => ⟨x,1⟩
private def point {a : F p} (v : K a) : Option (F p) :=
  if v.im=0 then none else some (v.re/v.im)
private def weight {a : F p} (v : K a) := if v.im=0 then v.re else v.im

private theorem canonical {a : F p} (v : K a) :
    algebraMap (F p) (K a) (weight v)*base a (point v)=v := by
  rcases v with ⟨x,y⟩
  by_cases h : y=0
  · subst y; ext <;> simp [weight,point,base]
  · ext <;> simp [weight,point,base,h]; field_simp

private theorem base_ne {a : F p} (i : Option (F p)) : base a i ≠ 0 := by
  cases i <;> simp [base,QuadraticAlgebra.ext_iff]

private theorem point_base {a : F p} (i : Option (F p)) : point (base a i)=i := by
  cases i <;> simp [point,base]

private theorem weight_ne {a : F p} {v : K a} (h : v≠0) : weight v≠0 := by
  intro z; apply h
  rw [← canonical v,z,map_zero,zero_mul]

private theorem point_scale {a : F p} (c : F p) (hc : c≠0) (v : K a) :
    point (algebraMap (F p) (K a) c*v)=point v := by
  by_cases z : v.im=0
  · simp [point,z]
  · simp [point,hc,z]; field_simp

private theorem det_mul {a : F p} (c u v : K a) :
    det (c*u) (c*v)=c.norm*det u v := by
  simp [det,QuadraticAlgebra.norm_def]; ring

private theorem det_scale {a : F p} (c d : F p) (u v : K a) :
    det (algebraMap (F p) (K a) c*u) (algebraMap (F p) (K a) d*v)=c*d*det u v := by
  simp [det]; ring

private theorem phases {a : F p} [Fact (∀ r : F p,r^2≠a+0*r)]
    (hb : Odd b) (hp : p+1=e*b) :
    ∃ f : ZMod b → K a, Function.Injective f ∧ f 0=1 ∧
      (∀ x y, f (x+y)=f x*f y) ∧ (∀ x, (f x)^b=1) ∧
      (∀ x, (f x).norm=1) := by
  classical
  let : Fintype (K a) := Fintype.ofEquiv (F p × F p) (QuadraticAlgebra.equivProd a 0).symm
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(K a)ˣ)
  have cardK : Fintype.card (K a)=p*p := by
    simpa only [Fintype.card_prod,ZMod.card] using Fintype.card_congr (QuadraticAlgebra.equivProd a 0)
  rw [Nat.card_eq_fintype_card,Fintype.card_units,cardK] at hg
  have ppos := (Fact.out : Nat.Prime p).pos
  have mulP : (p-1)*(p+1)=p*p-1 := by
    have z : p-1+1=p := by omega
    nlinarith [Nat.sub_add_cancel (show 1≤p*p from Nat.mul_pos ppos ppos),congrArg (·*p) z]
  have hd : b∣orderOf g := ⟨(p-1)*e,by rw [hg,←mulP,hp]; ring⟩
  let w := g^(orderOf g/b)
  have hw : orderOf w=b := orderOf_pow_orderOf_div (orderOf_pos g).ne' hd
  let B := Subgroup.zpowers w
  have bc : Nat.card B=b := (Nat.card_zpowers w).trans hw
  let E : Multiplicative (ZMod b) ≃* B :=
    zmodMulEquivOfGenerator (g:=(⟨w,Subgroup.mem_zpowers w⟩ : B))
      (fun x => by rcases x with ⟨x,⟨n,rfl⟩⟩; exact ⟨n,rfl⟩) bc
  let f (x : ZMod b) : K a := (E (Multiplicative.ofAdd x) : (K a)ˣ)
  have powb (x : ZMod b) : (f x)^b=1 := by
    have h : (E (Multiplicative.ofAdd x))^Fintype.card B=1 := pow_card_eq_one
    rw [← Nat.card_eq_fintype_card,bc] at h
    exact congrArg (fun y : B => ((y : (K a)ˣ) : K a)) h
  refine ⟨f,fun x y eq => ?_,?_,fun x y => ?_,powb,fun x => ?_⟩
  · exact E.injective (Subtype.ext (Units.ext eq))
  · change (((E 1 : B) : (K a)ˣ) : K a)=1; simp
  · change (((E (Multiplicative.ofAdd x * Multiplicative.ofAdd y) : B) : (K a)ˣ) : K a)=_
    rw [map_mul]; rfl
  · apply trivial_scalar hb hp
    rw [←map_pow,powb]; simp

private def borderSign (p : ℕ) [Fact p.Prime] : Option (F p) → ℤ
  | none => 1
  | some _ => quadraticChar (F p) (-1)

private theorem char_base {a : F p} (i j : Option (F p)) :
    quadraticChar (F p) (det (base a i) (base a j)) =
      borderSign p i*paley (F p) ℤ i j := by
  cases i with
  | none => cases j <;> simp [det,base,paley,borderSign]
  | some x =>
    cases j with
    | none => simp [det,base,paley,borderSign]
    | some y =>
      simp only [det,base,paley,borderSign,mul_one,one_mul,Int.cast_id]
      rw [show x-y=(-1)*(y-x) by ring,map_mul]

private theorem sign_mul {a b : ℤ} (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
    a*b=1 ∨ a*b= -1 := by rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide

private theorem signed_conference {X Y : Type} [Fintype X] [Fintype Y]
    {q : ℤ} (E : X ≃ Y) (P : Matrix Y Y ℤ) (hP : Conference P q)
    (C : Matrix X X ℤ) (r c : X → ℤ) (hr : ∀ i,r i=1 ∨ r i= -1)
    (hc : ∀ i,c i=1 ∨ c i= -1) (eq : ∀ i j,C i j=r i*c j*P (E i) (E j)) :
    Conference C q := by
  have dot (i j : X) : ∑ t,C i t*C j t=r i*r j*∑ t,P (E i) t*P (E j) t := by
    rw [← E.sum_comp (fun t => P (E i) t*P (E j) t),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [eq,eq]
    rcases hc t with h|h <;> rw [h] <;> ring
  constructor
  · intro i; simp [eq,hP.diag]
  · intro i j ne
    rw [eq]; exact sign_mul (sign_mul (hr i) (hc j)) (hP.off _ _ (E.injective.ne ne))
  · intro i; rw [dot,hP.norm]; rcases hr i with h|h <;> simp [h]
  · intro i j ne; rw [dot,hP.orthogonal (E i) (E j) (E.injective.ne ne),mul_zero]

/-- Both Paley types have a conference matrix in projective orbit coordinates.
The two phases in each entry have a simultaneous cyclic translation symmetry. -/
theorem conference (he : e=2 ∨ e=4) (hb : Odd b) (hp : p+1=e*b) :
    ∃ C : Matrix (Fin e × ZMod b) (Fin e × ZMod b) ℤ,
      Conference C (p:ℤ) ∧ (∀ i j, C j i=quadraticChar (F p) (-1)*C i j) ∧
      ∀ i j x y t, C (i,x+t) (j,y+t)=C (i,x) (j,y) := by
  classical
  have pn : ringChar (F p)≠2 := by
    rw [ZMod.ringChar_zmod_n]
    rcases he with rfl|rfl <;> omega
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare pn
  let : Fact (∀ r : F p,r^2≠a+0*r) := ⟨fun r hr => ha ⟨r,by simpa [pow_two] using hr.symm⟩⟩
  obtain ⟨f,inj,fzero,fadd,fb,fn⟩ := phases (a:=a) hb hp
  have fnz (t : ZMod b) : f t≠0 := by intro h; simpa [h,(NeZero.pos b).ne'] using fb t
  let act (t : ZMod b) (i : Option (F p)) := point (f t*base a i)
  have natural (t : ZMod b) (v : K a) (nz : v≠0) :
      act t (point v)=point (f t*v) := by
    calc
      act t (point v) = point (algebraMap (F p) (K a) (weight v)*(f t*base a (point v))) :=
        (point_scale _ (weight_ne nz) _).symm
      _ = point (f t*v) := by rw [mul_left_comm,canonical]
  have free (t : ZMod b) (i : Option (F p)) (eq : act t i=i) : t=0 := by
    have w := canonical (f t*base a i)
    change point (f t*base a i)=i at eq
    rw [eq] at w
    have scalar := mul_right_cancel₀ (base_ne i) w
    have hpwr := fb t
    rw [←scalar,←map_pow] at hpwr
    have fixed := trivial_scalar hb hp _ ((algebraMap (F p) (K a)).injective (hpwr.trans (map_one _).symm))
    exact inj (by rw [←scalar,fixed,map_one,fzero])
  obtain ⟨I,FI,E,move⟩ := orbitChart act (fun i => by simp [act,fzero,point_base])
    (fun s t i => by
      change act t (point (f s*base a i))=_
      rw [natural _ _ (mul_ne_zero (fnz s) (base_ne i))]
      simp only [act,fadd]; congr 1; ring) free
  let _ : Fintype I := FI
  have cardI : Fintype.card I=e := by
    have cnt := Fintype.card_congr E
    rw [Fintype.card_prod,ZMod.card,Fintype.card_option,ZMod.card,hp] at cnt
    exact Nat.eq_of_mul_eq_mul_right (NeZero.pos b) cnt
  let L : Fin e ≃ I := (Fintype.equivFinOfCardEq cardI).symm
  let E' : Fin e × ZMod b ≃ Option (F p) := (Equiv.prodCongr L (Equiv.refl _)).trans E
  let v (i : Fin e × ZMod b) : K a := f i.2 * base a (E (L i.1,0))
  have vn (i : Fin e × ZMod b) : v i≠0 := mul_ne_zero (fnz _) (base_ne _)
  have pt (i : Fin e × ZMod b) : point (v i)=E' i := by
    change act i.2 (E (L i.1,0))=E (L i.1,i.2); simpa using move (L i.1) 0 i.2
  let C : Matrix (Fin e × ZMod b) (Fin e × ZMod b) ℤ :=
    fun i j => quadraticChar (F p) (det (v i) (v j))
  let s (i : Fin e × ZMod b) := quadraticChar (F p) (weight (v i))
  have sig (i) : s i=1 ∨ s i= -1 := quadraticChar_dichotomy (weight_ne (vn i))
  have bs (i : Option (F p)) : borderSign p i=1 ∨ borderSign p i= -1 := by
    cases i with
    | none => exact Or.inl rfl
    | some x => exact quadraticChar_dichotomy (neg_ne_zero.mpr one_ne_zero)
  refine ⟨C,?_,?_,?_⟩
  · have H := paley_conference (F p) ℤ pn
    rw [ZMod.card] at H
    apply signed_conference E' _ H C (fun i => s i*borderSign p (E' i)) s
      (fun i => sign_mul (sig i) (bs _)) sig
    intro i j
    dsimp only [C]
    conv_lhs => rw [←canonical (v i),←canonical (v j),det_scale,map_mul,map_mul,
      pt i,pt j,char_base]
    dsimp only [s]; ring
  · intro i j
    change quadraticChar _ (det (v j) (v i))=_
    rw [show det (v j) (v i)=(-1)*det (v i) (v j) by dsimp [det]; ring,map_mul]
  · intro i j x y t
    have step (i : Fin e) (x : ZMod b) : v (i,x+t)=f t * v (i,x) := by
      dsimp [v]; rw [fadd]; ring
    change quadraticChar _ (det (v (i,x+t)) (v (j,y+t)))=_
    rw [step,step,det_mul,fn,one_mul]

/-- Ordinary Paley starters in sixteen cyclic blocks, for either denominator. -/
theorem of_prime (he : e=2 ∨ e=4) (hb : Odd b) (hp : p+1=e*b) :
    ∃ h : Fin 4 → Fin 4 → ZMod b → ℤ, IsMH (m:=0) (develop h) := by
  obtain ⟨C,hc,hs,inv⟩ := conference he hb hp
  exact HadamardPaleyDevelopedConference.of_conference he hb hp C hc hs inv

#print axioms conference
#print axioms of_prime

end HadamardPaleyFourBlocks
