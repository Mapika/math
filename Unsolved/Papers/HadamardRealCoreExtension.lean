import Unsolved.Papers.HadamardModularExtension

/-!
# An extension from a skew Hadamard matrix and an ordinary Hadamard matrix

Conjugate the skew matrix by its first row of signs, remove the first index
and zero its diagonal. In the other block negate the core of a normalized
Hadamard matrix. Its row sums are then one. Neither core requires a prime
order. The inner Hadamard matrix may even be modular at the desired modulus.
-/

namespace HadamardRealCoreExtension

open HadamardModular HadamardCharacterBlock
open scoped BigOperators

/-- The ordinary skew-Hadamard conditions over the integers. Distinct rows
are orthogonal, and skewness holds after subtracting the identity. -/
structure IsSkewHadamard {ι : Type*} [Fintype ι] (H : Matrix ι ι ℤ) : Prop where
  sign : ∀ i j, H i j = 1 ∨ H i j = -1
  orthogonal : ∀ i j, i ≠ j → ∑ t, H i t * H j t = 0
  diag : ∀ i, H i i = 1
  skew : ∀ i j, i ≠ j → H i j + H j i = 0

def HasSkewHadamard (n : ℕ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) ℤ, IsSkewHadamard H

private theorem sign_square {a : ℤ} (ha : a=1 ∨ a= -1) : a*a=1 := by
  rcases ha with rfl | rfl <;> norm_num

private theorem sign_mul {a b : ℤ} (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
    a*b=1 ∨ a*b= -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private theorem normalize_skew {p : ℕ} {H : Matrix (Fin (p+1)) (Fin (p+1)) ℤ}
    (h : IsSkewHadamard H) :
    ∃ M : Matrix (Fin (p+1)) (Fin (p+1)) ℤ, IsSkewHadamard M ∧
      (∀ i, M 0 i=1) ∧ (∀ i : Fin p, M i.succ 0= -1) := by
  let M : Matrix _ _ ℤ := fun i j => H 0 i * H i j * H 0 j
  have hn : IsSkewHadamard M := by
    constructor
    · exact fun i j => sign_mul (sign_mul (h.sign ..) (h.sign ..)) (h.sign ..)
    · intro i j hij
      calc
        ∑ t, M i t * M j t = ∑ t, H 0 i * H 0 j * (H i t * H j t) := by
          apply Finset.sum_congr rfl
          intro t _
          dsimp [M]
          calc
            _ = H 0 i * H 0 j * (H i t * H j t) * (H 0 t * H 0 t) := by ring
            _ = _ := by rw [sign_square (h.sign ..),mul_one]
        _ = 0 := by rw [← Finset.mul_sum,h.orthogonal i j hij,mul_zero]
    · intro i; simp [M,h.diag,sign_square (h.sign ..)]
    · intro i j hij
      dsimp [M]; linear_combination H 0 i * H 0 j * h.skew i j hij
  have hr (i) : M 0 i=1 := by simp [M,h.diag,sign_square (h.sign ..)]
  exact ⟨M,hn,hr,fun i => by have hi := hn.skew i.succ 0 i.succ_ne_zero; rw [hr] at hi; omega⟩

/-- Delete one index of a conjugate-normalized skew matrix and remove its
diagonal to obtain the required skew core. -/
theorem skew_core {p : ℕ} (h : HasSkewHadamard (p+1)) :
    ∃ C : Matrix (Fin p) (Fin p) ℤ, SkewCore C := by
  obtain ⟨_,hH⟩ := h
  obtain ⟨M,hM,hr,hc⟩ := normalize_skew hH
  let D : Matrix (Fin p) (Fin p) ℤ := fun i j => M i.succ j.succ
  let C : Matrix (Fin p) (Fin p) ℤ := fun i j => D i j - if i=j then 1 else 0
  have hrow (i : Fin p) : ∑ t, D i t = 1 := by
    have hh := hM.orthogonal i.succ 0 i.succ_ne_zero
    simp [Fin.sum_univ_succ,hr,hc] at hh
    dsimp [D]; omega
  have hpairs (i j : Fin p) (hij : i ≠ j) : ∑ t, D i t*D j t = -1 := by
    have hh := hM.orthogonal i.succ j.succ (fun h => hij (Fin.succ_inj.mp h))
    simp [Fin.sum_univ_succ,hc] at hh
    dsimp [D]; omega
  have hsk (i j : Fin p) (hij : i≠j) : D i j+D j i=0 :=
    hM.skew _ _ (fun h => hij (Fin.succ_inj.mp h))
  refine ⟨C, ?_⟩
  constructor
  · intro i; simp [C,D,hM.diag]
  · intro i j hij; simpa [C,D,hij] using hM.sign i.succ j.succ
  · intro i j; by_cases hij : i=j
    · subst j; simp [C,D,hM.diag]
    · simpa [C,hij,Ne.symm hij] using hsk i j hij
  · intro i; simp [C,Finset.sum_sub_distrib,hrow]
  · intro i j hij
    simp only [C, sub_mul, mul_sub, Finset.sum_sub_distrib]
    simp [hpairs i j hij, mul_ite, ite_mul, hij]
    linear_combination -(hsk i j hij)

/-- The negated interior of a normalized sign matrix is a regular core. -/
theorem regular_core {m q : ℕ} (h : HasMH m (q+1)) :
    ∃ B : Matrix (Fin q) (Fin q) (ZMod m), RegularCore B := by
  obtain ⟨M,hM,hr,hc⟩ := normalized h
  let B : Matrix (Fin q) (Fin q) (ZMod m) := fun i j => -M i.succ j.succ
  refine ⟨B, ?_⟩
  constructor
  · intro i j; rcases hM.sign i.succ j.succ with he | he <;> simp [B,he]
  · intro i
    have hh : 1 + ∑ t : Fin q, M i.succ t.succ = 0 := by
      simpa [Fin.sum_univ_succ,hr,hc] using hM.orthogonal i.succ 0 i.succ_ne_zero
    simp only [B,Finset.sum_neg_distrib]
    linear_combination -hh
  · intro i j hij
    have hh : 1 + ∑ t : Fin q, M i.succ t.succ * M j.succ t.succ = 0 := by
      simpa [Fin.sum_univ_succ,hc] using hM.orthogonal i.succ j.succ
        (fun h => hij (Fin.succ_inj.mp h))
    simp only [B,neg_mul_neg]; linear_combination hh

private theorem reduce_core {m p : ℕ} {C : Matrix (Fin p) (Fin p) ℤ} (h : SkewCore C) :
    SkewCore (fun i j => (C i j : ZMod m)) := by
  constructor
  · intro i; simp [h.diag]
  · intro i j hij; rcases h.off i j hij with he | he <;> simp [he]
  · intro i j; rw [← Int.cast_add, h.skew]; simp
  · intro i; rw [← Int.cast_sum,h.balanced]; simp
  · intro i j hij; simp only [← Int.cast_mul, ← Int.cast_sum, h.pairs i j hij]; norm_num

/-- A skew order `p+1` and a modular Hadamard inner order `q+1` give a
step of size `p*q-1` at every matching positive order. -/
theorem step {m p q n : ℕ} (hP : HasSkewHadamard (p+1)) (hQ : HasMH m (q+1))
    (hpq : (p:ZMod m)*q=1) (hn : (n:ZMod m)=q) (h : HasMH m (n+1)) :
    HasMH m (n+p*q) := by
  obtain ⟨C,hC⟩ := skew_core hP
  obtain ⟨B,hB⟩ := regular_core hQ
  have hc := reduce_core (m:=m) hC
  have hs := extend_sign h (block _ B) (block_sign hc hB) (block_row hc hB)
    (fun i j hij => by simpa [hn] using block_pairs hc hB (by simpa using hpq) i j hij)
    (by simpa [Fintype.card_prod] using hpq)
  simpa using hs

/-- An ordinary integral inner matrix supplies the preceding modular hypothesis. -/
theorem step_integer {m p q n : ℕ} (hP : HasSkewHadamard (p+1))
    (Q : Matrix (Fin (q+1)) (Fin (q+1)) ℤ) (hs : ∀ i j, Q i j=1 ∨ Q i j= -1)
    (ho : ∀ i j, i≠j → ∑ t, Q i t*Q j t=0)
    (hpq : (p:ZMod m)*q=1) (hn : (n:ZMod m)=q) (h : HasMH m (n+1)) :
    HasMH m (n+p*q) := by
  apply step hP _ hpq hn h
  refine ⟨fun i j => (Q i j : ZMod m), ?_, ?_⟩
  · intro i j; rcases hs i j with he | he <;> simp [he]
  · intro i j hij; simp only [← Int.cast_mul,← Int.cast_sum,ho i j hij,Int.cast_zero]

/-- Relabeling rows and columns together preserves skewness. -/
theorem of_fintype {ι : Type*} [Fintype ι] {H : Matrix ι ι ℤ} (h : IsSkewHadamard H) :
    HasSkewHadamard (Fintype.card ι) := by
  classical
  let e := (Fintype.equivFin ι).symm
  refine ⟨fun i j => H (e i) (e j), ⟨fun _ _ => h.sign .., ?_, fun _ => h.diag _, ?_⟩⟩
  · intro i j hij
    exact (e.sum_comp (fun t => H (e i) t * H (e j) t)).trans
      (h.orthogonal _ _ (fun he => hij (e.injective he)))
  · exact fun i j hij => h.skew _ _ (fun he => hij (e.injective he))

private theorem transpose_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℤ} (h : IsSkewHadamard H) (i j : ι) (hij : i≠j) :
    ∑ t, H t i * H t j = 0 := by
  have htr (t k : ι) : H t k = (if t=k then 2 else 0) - H k t := by
    by_cases he : t=k
    · subst t; simp [h.diag]
    · simp only [if_neg he]; linear_combination h.skew t k he
  have he (t : ι) : H t i*H t j = H i t*H j t -
      (if t=i then 2*H j i else 0) - (if t=j then 2*H i j else 0) := by
    rw [htr t i, htr t j]
    by_cases hi : t=i <;> by_cases hj : t=j
    · exact (hij (hi.symm.trans hj)).elim
    · subst t; simp [hj]; ring
    · subst t; simp [hi]; ring
    · simp [hi,hj]
  simp only [he, Finset.sum_sub_distrib, h.orthogonal i j hij]
  simp
  linear_combination -2 * h.skew i j hij

private def doubled {ι : Type*} (H : Matrix ι ι ℤ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ
  | .inl i, .inl j => H i j
  | .inl i, .inr j => H i j
  | .inr i, .inl j => -H j i
  | .inr i, .inr j => H j i

/-- The skew doubling construction, with the second block row formed from
the transpose and its negative. -/
theorem skew_double {n : ℕ} (h : HasSkewHadamard n) : HasSkewHadamard (2*n) := by
  obtain ⟨H,h⟩ := h
  have hh : IsSkewHadamard (doubled H) := by
    constructor
    · rintro (i|i) (j|j)
      · exact h.sign i j
      · exact h.sign i j
      · rcases h.sign j i with he|he <;> simp [doubled,he]
      · exact h.sign j i
    · rintro (i|i) (j|j) hij
      · have he : i≠j := fun e => hij (congrArg Sum.inl e)
        simp [doubled,Fintype.sum_sum_type,h.orthogonal i j he]
      · simp [doubled,Fintype.sum_sum_type]
      · simp [doubled,Fintype.sum_sum_type]
      · have he : i≠j := fun e => hij (congrArg Sum.inr e)
        simp [doubled,Fintype.sum_sum_type, transpose_orthogonal h i j he]
    · rintro (i|i) <;> exact h.diag i
    · rintro (i|i) (j|j) hij
      · exact h.skew i j (fun e => hij (congrArg Sum.inl e))
      · simp [doubled]
      · simp [doubled]
      · exact h.skew j i (fun e => hij (congrArg Sum.inr e.symm))
  simpa [two_mul] using of_fintype hh

/-- Border a Paley skew character table, keeping opposite signs in the
first column and first row so that skewness is retained. -/
theorem paley_skew (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ho : ringChar F≠2) (h4 : Fintype.card F%4=3) :
    HasSkewHadamard (Fintype.card F+1) := by
  let C := characterTable F ℤ
  have hc : SkewCore C := character_spec F ℤ ho h4
  have hr := regular_spec hc
  let H : Matrix (Option F) (Option F) ℤ := fun i j => match i,j with
    | none, _ => 1
    | some _, none => -1
    | some a, some b => regular C a b
  have hh : IsSkewHadamard H := by
    constructor
    · rintro (_|i) (_|j) <;> first | exact Or.inl rfl | exact Or.inr rfl | exact hr.sign _ _
    · rintro (_|i) (_|j) hij
      · exact (hij rfl).elim
      · simp [H,Fintype.sum_option,hr.row]
      · simp [H,Fintype.sum_option,hr.row]
      · have he : i≠j := fun e => hij (congrArg some e)
        simp [H,Fintype.sum_option,hr.pairs i j he]
    · rintro (_|i)
      · rfl
      · simp [H,regular,hc.diag]
    · rintro (_|i) (_|j) hij
      · exact (hij rfl).elim
      · simp [H]
      · simp [H]
      · have he : i≠j := fun e => hij (congrArg some e)
        simpa [H,regular,he,Ne.symm he] using hc.skew i j
  simpa using of_fintype hh

#print axioms skew_core
#print axioms step_integer
#print axioms skew_double
#print axioms paley_skew

end HadamardRealCoreExtension
