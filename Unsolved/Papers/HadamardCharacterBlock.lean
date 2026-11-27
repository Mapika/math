import Unsolved.Papers.HadamardModSevenPaley

/-!
# Two character tables give a modular Hadamard extension

Place a regular sign block on the diagonal of a skew character table,
and replace each off-diagonal sign by a constant block. The two possible
off-diagonal inner products agree modulo a modulus dividing p*q-1.
The resulting steps for Problem 11 of arXiv:2610.27175 are 56 and 252.
-/

namespace HadamardCharacterBlock
open scoped BigOperators

/-- Additive translates of a skew quadratic character give a conference core. -/
structure SkewCore {ι R : Type*} [Fintype ι] [CommRing R] (C : Matrix ι ι R) : Prop where
  diag : ∀ i, C i i = 0
  off : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1
  skew : ∀ i j, C i j + C j i = 0
  balanced : ∀ i, ∑ t, C i t = 0
  pairs : ∀ i j, i ≠ j → ∑ t, C i t*C j t = -1

/-- The diagonal sign block has row sums one and distinct row products minus one. -/
structure RegularCore {ι R : Type*} [Fintype ι] [CommRing R] (B : Matrix ι ι R) : Prop where
  sign : ∀ i j, B i j = 1 ∨ B i j = -1
  row : ∀ i, ∑ t, B i t = 1
  pairs : ∀ i j, i ≠ j → ∑ t, B i t*B j t = -1

/-- A skew core plus the identity provides the regular sign block. -/
def regular {ι R : Type*} [DecidableEq ι] [CommRing R] (C : Matrix ι ι R) : Matrix ι ι R :=
  fun i j => C i j + if i=j then 1 else 0

theorem regular_spec {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {C : Matrix ι ι R} (h : SkewCore C) : RegularCore (regular C) := by
  constructor
  · intro i j
    by_cases e : i=j
    · subst j; simp [regular,h.diag]
    · simpa [regular,e] using h.off i j e
  · intro i
    simp [regular,Finset.sum_add_distrib,h.balanced]
  · intro i j hij
    simp only [regular,add_mul,mul_add,Finset.sum_add_distrib]
    simp [h.pairs i j hij, mul_ite, ite_mul, hij]
    linear_combination h.skew i j

def block {ι κ R : Type*} [DecidableEq ι] [CommRing R]
    (C : Matrix ι ι R) (B : Matrix κ κ R) : Matrix (ι × κ) (ι × κ) R :=
  fun i j => C i.1 j.1 + if i.1=j.1 then B i.2 j.2 else 0

theorem block_sign {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [CommRing R]
    {C : Matrix ι ι R} {B : Matrix κ κ R} (hC : SkewCore C) (hB : RegularCore B)
    (i j : ι × κ) : block C B i j = 1 ∨ block C B i j = -1 := by
  by_cases h : i.1=j.1
  · simpa [block,h,hC.diag] using hB.sign i.2 j.2
  · simpa [block,h] using hC.off _ _ h

theorem block_row {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [CommRing R]
    {C : Matrix ι ι R} {B : Matrix κ κ R} (hC : SkewCore C) (hB : RegularCore B)
    (i : ι × κ) : ∑ t, block C B i t = 1 := by
  classical
  simp [Fintype.sum_prod_type,block,Finset.sum_add_distrib,Finset.sum_ite_irrel,
    hB.row, nsmul_eq_mul, ← Finset.mul_sum, hC.balanced]

theorem block_pairs {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [CommRing R]
    {C : Matrix ι ι R} {B : Matrix κ κ R} (hC : SkewCore C) (hB : RegularCore B)
    (hc : (Fintype.card ι:R) * (Fintype.card κ:R) = 1) (i j : ι × κ) (hne : i ≠ j) :
    ∑ t, block C B i t * block C B j t = -(Fintype.card κ : R) := by
  classical
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  rw [Fintype.sum_prod_type]
  by_cases he : a=c
  · subst c
    have hbd : b ≠ d := fun e => hne (e ▸ rfl)
    let z := (Fintype.card κ : R)
    have row (u : ι) : ∑ t, block C B (a,b) (u,t)*block C B (a,d) (u,t) =
        z + if a=u then -1-z else 0 := by
      by_cases hu : a=u
      · subst u; simp [block,hC.diag,hB.pairs b d hbd]
      · rcases hC.off a u hu with h | h <;> simp [block,hu,h,z]
    simp only [row,Finset.sum_add_distrib]
    simp [z,nsmul_eq_mul,hc]
    ring
  · let z := (Fintype.card κ : R)
    have row (u : ι) : ∑ t, block C B (a,b) (u,t)*block C B (c,d) (u,t) =
        z*(C a u*C c u) + (if a=u then C c a else 0) + (if c=u then C a c else 0) := by
      by_cases ha : a=u
      · subst u
        simp [block,hC.diag,Ne.symm he,← Finset.sum_mul,hB.row]
      · by_cases hcu : c=u
        · subst u; simp [block,hC.diag,ha,← Finset.mul_sum,hB.row]
        · simp [block,ha,hcu,z,nsmul_eq_mul]
    simp only [row,Finset.sum_add_distrib,← Finset.mul_sum,hC.pairs a c he]
    simp [z]
    linear_combination hC.skew a c


/-- Paley's skew character table, reduced into any coefficient ring. -/
def characterTable (F R : Type*) [Field F] [Fintype F] [DecidableEq F] [CommRing R] : Matrix F F R :=
  fun i j => (quadraticChar F (j-i) : R)

theorem character_spec (F R : Type*) [Field F] [Fintype F] [DecidableEq F] [CommRing R]
    (ho : ringChar F ≠ 2) (hfour : Fintype.card F % 4 = 3) :
    SkewCore (characterTable F R) := by
  have hneg := quadraticChar_neg_one_iff_not_isSquare.mpr
    (show ¬IsSquare (-1 : F) by simp [FiniteField.isSquare_neg_one_iff, hfour])
  constructor
  · intro i; simp [characterTable]
  · intro i j h
    rcases quadraticChar_dichotomy (sub_ne_zero.mpr h.symm) with hp | hn
    · left; simp [characterTable,hp]
    · right; simp [characterTable,hn]
  · intro i j
    have e : quadraticChar F (i-j) = -quadraticChar F (j-i) := by
      rw [show i-j = (-1)*(j-i) by ring,map_mul,hneg,neg_one_mul]
    simp [characterTable,e]
  · intro i
    have h : ∑ t, quadraticChar F (t-i) = 0 :=
      ((Equiv.subRight i).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero ho)
    simp only [characterTable,← Int.cast_sum,h,Int.cast_zero]
  · intro i j h
    simp only [characterTable,← Int.cast_mul,← Int.cast_sum,
      HadamardModSeven.Paley.character_correlation ho i j h,Int.cast_neg,Int.cast_one]

open HadamardModSeven

private theorem grow {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {P : Matrix ι ι (ZMod 7)} {Q : Matrix κ κ (ZMod 7)} (hP : SkewCore P) (hQ : SkewCore Q)
    (hc : (Fintype.card ι : ZMod 7) * Fintype.card κ = 1) {n : ℕ} (h : HasMH (n+1))
    (hr : (n:ZMod 7) = Fintype.card κ) : HasMH (n + Fintype.card ι * Fintype.card κ) := by
  have hreg := regular_spec hQ
  have hi := extend_sign h (block P (regular Q)) (block_sign hP hreg) (block_row hP hreg)
    (fun i j hij => by simpa [hr] using block_pairs hP hreg hc i j hij)
    (by simpa [Fintype.card_prod] using hc)
  simpa using hi

private theorem prime_grow (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p%4=3) (hq : q%4=3) (hc : (p:ZMod 7)*q=1)
    {n : ℕ} (h : HasMH (n+1)) (hn : (n:ZMod 7)=q) : HasMH (n+p*q) := by
  have cp := character_spec (ZMod p) (ZMod 7) (by rw [ZMod.ringChar_zmod_n]; omega) (by simpa using hp)
  have cq := character_spec (ZMod q) (ZMod 7) (by rw [ZMod.ringChar_zmod_n]; omega) (by simpa using hq)
  simpa using grow cp cq (by simpa using hc) h (by simpa using hn)

theorem step_three (n : ℕ) (hr : n%7=3) (h : HasMH n) : HasMH (n+252) := by
  cases n with
  | zero => contradiction
  | succ n =>
    have hn : n%7=2 := by omega
    have he : (n:ZMod 7)=23 := by
      apply Fin.ext
      exact hn
    have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
    exact prime_grow 11 23 rfl rfl (by decide) h he

theorem step_five (n : ℕ) (hr : n%7=5) (h : HasMH n) : HasMH (n+252) := by
  cases n with
  | zero => contradiction
  | succ n =>
    have hn : n%7=4 := by omega
    have he : (n:ZMod 7)=11 := by
      apply Fin.ext
      exact hn
    have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    exact prime_grow 23 11 rfl rfl (by decide) h he

theorem step_six (n : ℕ) (hr : n%7=6) (h : HasMH n) : HasMH (n+56) := by
  cases n with
  | zero => contradiction
  | succ n =>
    have hn : n%7=5 := by omega
    have he : (n:ZMod 7)=19 := by
      apply Fin.ext
      exact hn
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    exact prime_grow 3 19 rfl rfl (by decide) h he

#print axioms step_three
#print axioms step_five
#print axioms step_six

end HadamardCharacterBlock
