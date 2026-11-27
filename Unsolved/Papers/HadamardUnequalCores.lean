import Unsolved.Papers.HadamardRealCoreExtension

/-!
# Modular Hadamard matrices assembled from unequal diagonal blocks

Lee–Szöllősi, Definition 3.2 and Lemma 3.6 (https://arxiv.org/abs/1307.1981),
treat a direct sum of two modular designs; Kuperberg uses that construction
in Sections 3 and 4 (https://arxiv.org/abs/1409.0148). The block calculation
here allows an arbitrary number of diagonal blocks and signed off-diagonal
rectangles. The skew-conference specialization uses ordinary skew Hadamard
orders. For the underlying existence results see https://arxiv.org/abs/2301.02751.
-/

namespace HadamardUnequalCores
open HadamardModular HadamardRealCoreExtension
open scoped BigOperators

section Weighted

variable {ι R : Type*} [DecidableEq ι] [CommRing R] {u : ι → ℕ}

/-- Fill the diagonal rectangles with the given square matrices and the
other rectangles with their respective single entries of `C`. -/
def filled (C : Matrix ι ι R) (A : ∀ j, Matrix (Fin (u j)) (Fin (u j)) R) :
    Matrix (Σ j, Fin (u j)) (Σ j, Fin (u j)) R :=
  fun ⟨i,x⟩ ⟨j,y⟩ => if h : i=j then A i x (h.symm ▸ y) else C i j

variable [Fintype ι]
variable {C : Matrix ι ι R} {A : ∀ j, Matrix (Fin (u j)) (Fin (u j)) R}

/-- Within one block the other block sizes weight the squares of the outer entries. -/
theorem within (zero : ∀ i, C i i=0) (i : ι) (x y : Fin (u i)) :
    (∑ z, filled C A ⟨i,x⟩ z * filled C A ⟨i,y⟩ z) =
      (∑ j, (u j:R) * (C i j*C i j)) + ∑ z, A i x z*A i y z := by
  rw [Fintype.sum_sigma]
  have term (j : ι) : (∑ z : Fin (u j), filled C A ⟨i,x⟩ ⟨j,z⟩ * filled C A ⟨i,y⟩ ⟨j,z⟩) =
      (u j:R)*(C i j*C i j) + if i=j then (∑ z, A i x z*A i y z) else 0 := by
    by_cases h : i=j
    · subst j; simp [filled,zero]
    · simp [filled,h,nsmul_eq_mul]
  simp [term,Finset.sum_add_distrib]

/-- Between two blocks, the outer weighted row product is corrected by the
two actual diagonal-block row sums. No common size or symmetry is required. -/
theorem between (zero : ∀ i, C i i=0) {i j : ι} (hij : i≠j)
    (x : Fin (u i)) (y : Fin (u j)) :
    (∑ z, filled C A ⟨i,x⟩ z * filled C A ⟨j,y⟩ z) =
      (∑ k, (u k:R) * (C i k*C j k)) +
        (∑ z, A i x z)*C j i + C i j*(∑ z, A j y z) := by
  rw [Fintype.sum_sigma]
  have term (k : ι) : (∑ z : Fin (u k), filled C A ⟨i,x⟩ ⟨k,z⟩ * filled C A ⟨j,y⟩ ⟨k,z⟩) =
      (u k:R)*(C i k*C j k) + (if i=k then (∑ z, A i x z)*C j i else 0) +
        (if j=k then C i j*(∑ z, A j y z) else 0) := by
    by_cases hi : i=k
    · subst k; simp [filled,zero,Ne.symm hij,← Finset.sum_mul]
    · by_cases hj : j=k
      · subst k; simp [filled,zero,hi,← Finset.mul_sum]
      · simp [filled,hi,hj,nsmul_eq_mul]
  simp [term,Finset.sum_add_distrib]

end Weighted

/-- Orthogonality of a signed unequal-block matrix is equivalent to the
two weighted row conditions. This includes empty and singleton blocks. -/
theorem weighted_iff {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ι → ℕ}
    {C : Matrix ι ι (ZMod m)} {A : ∀ j, Matrix (Fin (u j)) (Fin (u j)) (ZMod m)}
    (zero : ∀ i, C i i=0) (off : ∀ i j, i≠j → C i j=1 ∨ C i j= -1)
    (sign : ∀ i, SignMatrix (A i)) :
    IsMH (filled C A) ↔
      (∀ i (x y : Fin (u i)), x≠y →
        (∑ k, (u k:ZMod m)*(C i k*C i k)) + ∑ z, A i x z*A i y z = 0) ∧
      (∀ i j, i≠j → ∀ (x : Fin (u i)) (y : Fin (u j)),
        (∑ k, (u k:ZMod m)*(C i k*C j k)) +
          (∑ z, A i x z)*C j i + C i j*(∑ z, A j y z) = 0) := by
  constructor
  · intro h
    constructor
    · intro i x y hxy
      rw [← within zero]
      exact h.orthogonal _ _ (fun e => hxy (eq_of_heq (Sigma.mk.inj e).2))
    · intro i j hij x y
      rw [← between zero hij]
      exact h.orthogonal _ _ (fun e => hij ((Sigma.mk.inj e).1))
  · rintro ⟨hdiag, hcross⟩
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩
      by_cases he : i=j
      · subst j; simpa [filled] using sign i x y
      · simpa [filled,he] using off i j he
    · rintro ⟨i,x⟩ ⟨j,y⟩ hne
      by_cases he : i=j
      · subst j
        exact (within zero i x y).trans (hdiag i x y (fun e => hne (congrArg (Sigma.mk i) e)))
      · exact (between zero he x y).trans (hcross i j he x y)

/-- A standard core with at least two rows forces its bordered size to
equal the total order modulo the modulus, independently of the outer signs.
Thus different size residues require a different inner correlation or a
block with fewer than two rows. -/
theorem core_size_forced {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ι → ℕ}
    {C : Matrix ι ι (ZMod m)} {A : ∀ j, Matrix (Fin (u j)) (Fin (u j)) (ZMod m)}
    (zero : ∀ j, C j j=0) (off : ∀ i j, i≠j → C i j=1 ∨ C i j= -1)
    (h : IsMH (filled C A)) (i : ι) (hu : 2≤u i)
    (hp : ∀ x y : Fin (u i), x≠y → ∑ t, A i x t*A i y t= -1) :
    (∑ j, u j : ℕ) ≡ u i+1 [MOD m] := by
  let x : Fin (u i) := ⟨0,by omega⟩
  let y : Fin (u i) := ⟨1,by omega⟩
  have hxy : x≠y := fun he => absurd (congrArg Fin.val he) (by decide : (0:ℕ)≠1)
  have hh := h.orthogonal (⟨i,x⟩ : Σ j, Fin (u j)) ⟨i,y⟩
    (fun e => hxy (eq_of_heq (Sigma.mk.inj e).2))
  have he (k : ι) : (u k:ZMod m)*(C i k*C i k) =
      (u k:ZMod m)-(if i=k then (u k:ZMod m) else 0) := by
    by_cases hk : i=k
    · subst k; simp [zero]
    · rcases off i k hk with eq|eq <;> simp [hk,eq]
  rw [within zero, hp x y hxy] at hh
  simp only [he, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hh
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  linear_combination hh

private def conference {b : ℕ} (H : Matrix (Fin b) (Fin b) ℤ) (i j : Fin b) : ℤ :=
  H i j - if i=j then 1 else 0

private theorem conference_pair {b : ℕ} {H : Matrix (Fin b) (Fin b) ℤ} (h : IsSkewHadamard H)
    (i j : Fin b) (hij : i≠j) : ∑ t, conference H i t*conference H j t = 0 := by
  simp only [conference, sub_mul, mul_sub, Finset.sum_sub_distrib]
  simp [h.orthogonal i j hij, mul_ite, ite_mul, hij]
  linear_combination -(h.skew i j hij)

/-- Normalized Hadamard cores can be chosen with independently prescribed
sizes. The widths are equal only as elements of the residue ring. -/
theorem skew_conference {m b : ℕ} (u : Fin b → ℕ) (r : ZMod m)
    (hskew : HasSkewHadamard b) (hcore : ∀ i, HasMH m (u i+1))
    (hsize : ∀ i, (u i:ZMod m)=r) (hcount : (b:ZMod m)*r=r+1) :
    HasMH m (∑ i, u i) := by
  classical
  obtain ⟨H,hH⟩ := hskew
  let C (i j : Fin b) : ZMod m := conference H i j
  have hz (i) : C i i=0 := by simp [C,conference,hH.diag]
  have hoff (i j) (hij : i≠j) : C i j=1 ∨ C i j= -1 := by
    rcases hH.sign i j with e|e <;> simp [C,conference,hij,e]
  have hanti (i j) (hij : i≠j) : C i j+C j i=0 := by
    simp only [C,conference,if_neg hij,if_neg (Ne.symm hij),sub_zero,← Int.cast_add,hH.skew i j hij,
      Int.cast_zero]
  have hsquare (i k) : C i k*C i k=1-(if i=k then 1 else 0) := by
    by_cases h : i=k
    · subst k; simp [hz]
    · rcases hoff i k h with e|e <;> simp [h,e]
  have horth (i j) (hij : i≠j) : ∑ k, C i k*C j k=0 := by
    simp only [C,← Int.cast_mul,← Int.cast_sum,conference_pair hH i j hij,Int.cast_zero]
  choose B hB using fun i => regular_core (hcore i)
  let A i : Matrix (Fin (u i)) (Fin (u i)) (ZMod m) := fun x y => -B i x y
  have hsig i : SignMatrix (A i) := by
    intro x y; rcases (hB i).sign x y with e|e <;> simp [A,e]
  have hrow i (x : Fin (u i)) : ∑ z, A i x z= -1 := by simp [A,Finset.sum_neg_distrib,(hB i).row]
  have hpairs i (x y : Fin (u i)) (hxy : x≠y) : ∑ z, A i x z*A i y z= -1 := by
    simp [A,(hB i).pairs x y hxy]
  have h : IsMH (filled C A) := by
    apply (weighted_iff hz hoff hsig).mpr
    constructor
    · intro i x y hxy
      simp only [hsize, ← Finset.mul_sum, hsquare, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, hpairs i x y hxy]
      linear_combination hcount
    · intro i j hij x y
      simp only [hsize,← Finset.mul_sum,horth i j hij,hrow,mul_zero,zero_add,neg_one_mul,mul_neg_one]
      linear_combination -(hanti i j hij)
  simpa [Fintype.card_sigma] using hasMH_of_fintype h

/-- Direct formulation for a target order: each *bordered* ingredient is
in the target residue class, and the orders of the unbordered cores sum to
the target. The outer arithmetic condition follows from these facts. -/
theorem of_partition {m b n : ℕ} (u : Fin b → ℕ) (hskew : HasSkewHadamard b)
    (hcore : ∀ i, HasMH m (u i+1)) (hsum : ∑ i, u i=n)
    (hres : ∀ i, u i+1 ≡ n [MOD m]) : HasMH m n := by
  let r : ZMod m := (n:ZMod m)-1
  have hr (i) : (u i:ZMod m)=r := by
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hres i)
    dsimp [r]; push_cast at hh; linear_combination hh
  have hcount : (b:ZMod m)*r=r+1 := by
    have hh := congrArg (fun v : ℕ => (v:ZMod m)) hsum
    simp only [Nat.cast_sum,hr,Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    rw [hh]; dsimp [r]; ring
  exact hsum ▸ skew_conference u r hskew hcore hr hcount

/-- A single arbitrary-sized core and the two small core sizes used by the
modulus-128 recurrence. There are `j` cores of size `r+m`, `k` of size
`r`, and one core of size `a`. -/
theorem two_small_sizes {m j k r a : ℕ}
    (hskew : HasSkewHadamard (j+k+1)) (large : HasMH m (a+1))
    (small : HasMH m (r+1)) (shifted : HasMH m (r+m+1))
    (har : (a:ZMod m)=r) (hbr : ((j+k:ℕ):ZMod m)*r=1) :
    HasMH m (a+(j+k)*r+j*m) := by
  let f : Fin (j+k) → ℕ := Fin.addCases (fun _ => r+m) (fun _ => r)
  let u : Fin (j+k+1) → ℕ := Fin.cons a f
  have hsum : ∑ i, u i = a+(j+k)*r+j*m := by
    simp [u,f,Fin.sum_univ_succ,Fin.sum_univ_add]; ring
  have hc : ∀ i, HasMH m (u i+1) := by
    refine Fin.cases large ?_
    exact Fin.addCases (fun i => by simpa [u,f] using shifted) (fun i => by simpa [u,f] using small)
  have hsize : ∀ i, (u i:ZMod m)=r := by
    refine Fin.cases har ?_
    exact Fin.addCases (fun i => by simp [u,f]) (fun i => by simp [u,f])
  have hcount : ((j+k+1 : ℕ):ZMod m)*r=(r:ZMod m)+1 := by
    push_cast at hbr ⊢; linear_combination hbr
  exact hsum ▸ skew_conference u r hskew hc hsize hcount

#print axioms weighted_iff
#print axioms core_size_forced
#print axioms skew_conference
#print axioms of_partition
#print axioms two_small_sizes

end HadamardUnequalCores
