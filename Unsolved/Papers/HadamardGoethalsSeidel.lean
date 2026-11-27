import Unsolved.Papers.HadamardModularExtension

/-!
# The Goethals–Seidel construction over any residue ring

Four sign functions on a finite additive abelian group give an order
four-times-the-group-size modular Hadamard matrix if the sum of their
four periodic autocorrelations vanishes at every nonzero shift.
The four finite cyclic certificates used at modulus seven specialize this array.
-/

namespace HadamardGoethalsSeidel
open scoped BigOperators
open HadamardModular

variable {ι : Type*} [AddCommGroup ι] [Fintype ι] {m : ℕ}

def corr (f g : (ι → ZMod m)) (s : ι) : ZMod m := ∑ t, f t * g (t + s)
private def conv (f g : (ι → ZMod m)) (s : ι) : ZMod m := ∑ t, f t * g (s - t)

private theorem corr_swap (f g : (ι → ZMod m)) (s : ι) : corr g f s = corr f g (-s) := by
  unfold corr
  rw [← Equiv.sum_comp (Equiv.addRight s) (fun t => f t * g (t + -s))]
  simp [mul_comm]

private theorem conv_swap (f g : (ι → ZMod m)) (s : ι) : conv g f s = conv f g s := by
  unfold conv
  rw [← (Equiv.subLeft s).sum_comp (fun t => f t * g (s - t))]
  simp [mul_comm]

private def pos (f : (ι → ZMod m)) (k : ι) : (ι → ZMod m) := fun t => f (t + k)
private def rev (f : (ι → ZMod m)) (k : ι) : (ι → ZMod m) := fun t => f (k - t)
private def dot (f g : (ι → ZMod m)) : ZMod m := ∑ t, f t * g t

private theorem dot_pp (f g : (ι → ZMod m)) (k l : ι) :
    dot (pos f k) (pos g l) = corr f g (l-k) := by
  unfold corr
  rw [← Equiv.sum_comp (Equiv.addRight k) (fun t => f t * g (t + (l-k)))]
  change (∑ t, f (t+k) * g (t+l)) = ∑ t, f (t+k) * g (t+k+(l-k))
  congr 1
  funext t
  congr 2; abel

private theorem dot_rr (f g : (ι → ZMod m)) (k l : ι) :
    dot (rev f k) (rev g l) = corr f g (l-k) := by
  unfold corr
  rw [← (Equiv.subLeft k).sum_comp (fun t => f t * g (t + (l-k)))]
  simp only [dot,rev,Equiv.subLeft_apply]
  congr 1
  funext t
  congr 2; abel

private theorem dot_pr (f g : (ι → ZMod m)) (k l : ι) :
    dot (pos f k) (rev g l) = conv f g (k+l) := by
  unfold conv
  rw [← Equiv.sum_comp (Equiv.addRight k) (fun t => f t * g ((k+l)-t))]
  change (∑ t, f (t+k) * g (l-t)) = ∑ t, f (t+k) * g (k+l-(t+k))
  congr 1
  funext t
  congr 2; abel

private theorem dot_rp (f g : (ι → ZMod m)) (k l : ι) :
    dot (rev f k) (pos g l) = conv f g (k+l) := by
  unfold conv
  rw [← (Equiv.subLeft k).sum_comp (fun t => f t * g ((k+l)-t))]
  simp only [dot,pos,rev,Equiv.subLeft_apply]
  congr 1
  funext t
  congr 2; abel

omit [AddCommGroup ι] in
private theorem dot_neg_left (f g : (ι → ZMod m)) : dot (-f) g = -dot f g := by simp [dot]
omit [AddCommGroup ι] in
private theorem dot_neg_right (f g : (ι → ZMod m)) : dot f (-g) = -dot f g := by simp [dot]

private def blocks (a b c d : (ι → ZMod m)) (x : ι) : Fin 4 → Fin 4 → (ι → ZMod m) :=
  ![![pos a (-x), rev b (-x), rev c (-x), rev d (-x)],
    ![-rev b (-x), pos a (-x), pos d x, -pos c x],
    ![-rev c (-x), -pos d x, pos a (-x), pos b x],
    ![-rev d (-x), pos c x, -pos b x, pos a (-x)]]

private theorem cross (a b c d : (ι → ZMod m)) (i j : Fin 4) (h : i ≠ j) (x y : ι) :
    ∑ l, dot (blocks a b c d x i l) (blocks a b c d y j l) = 0 := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals simp [Fin.sum_univ_four, blocks, dot_neg_left, dot_neg_right, dot_pp, dot_rr, dot_pr, dot_rp,
    conv_swap a b, conv_swap a c, conv_swap a d, conv_swap b c, conv_swap b d, conv_swap c d,
    corr_swap a b, corr_swap a c, corr_swap a d, corr_swap b c, corr_swap b d, corr_swap c d,
    sub_eq_add_neg, add_comm, add_assoc]

private theorem diagonal (a b c d : (ι → ZMod m)) (i : Fin 4) (x y : ι) :
    ∑ l, dot (blocks a b c d x i l) (blocks a b c d y i l) =
    corr a a (x-y) + corr b b (x-y) + corr c c (x-y) + corr d d (x-y) := by
  have even (f : (ι → ZMod m)) : corr f f (y-x) = corr f f (x-y) := by
    simpa using corr_swap f f (y-x)
  fin_cases i <;> simp [Fin.sum_univ_four, blocks, dot_neg_left, dot_neg_right, dot_pp, dot_rr,
    even, sub_neg_eq_add, add_comm, add_left_comm, add_assoc, ← sub_eq_add_neg]


/-- Sign values for one of the four entries of the array. -/
def IsSign (f : ι → ZMod m) : Prop := ∀ x, f x=1 ∨ f x= -1

omit [Fintype ι] [AddCommGroup ι] in
private theorem neg_sign {f : ι → ZMod m} (h : IsSign f) (x : ι) :
    -f x=1 ∨ -f x= -1 := by rcases h x with he | he <;> simp [he]

omit [Fintype ι] in
private theorem blocks_sign {a b c d : ι → ZMod m}
    (ha : IsSign a) (hb : IsSign b) (hc : IsSign c) (hd : IsSign d)
    (i j : Fin 4) (x y : ι) :
    blocks a b c d x i j y = 1 ∨ blocks a b c d x i j y = -1 := by
  fin_cases i <;> fin_cases j <;> first
    | exact ha _
    | exact hb _
    | exact hc _
    | exact hd _
    | exact neg_sign hb _
    | exact neg_sign hc _
    | exact neg_sign hd _

/-- The array with the block signs of Egan et al., Theorem 5. -/
def array (f : Fin 4 → ι → ZMod m) : Matrix (Fin 4 × ι) (Fin 4 × ι) (ZMod m) :=
  fun i j => blocks (f 0) (f 1) (f 2) (f 3) i.2 i.1 j.1 j.2

/-- The four-by-four matrix of row sums within each block. -/
def rowTotals (s : Fin 4 → ZMod m) : Matrix (Fin 4) (Fin 4) (ZMod m) :=
  !![s 0, s 1, s 2, s 3; -s 1, s 0, s 3, -s 2;
     -s 2, -s 3, s 0, s 1; -s 3, s 2, -s 1, s 0]

omit [Fintype ι] in
theorem array_sign (f : Fin 4 → ι → ZMod m) (h : ∀ k, IsSign (f k)) :
    SignMatrix (array f) :=
  fun i j => blocks_sign (h 0) (h 1) (h 2) (h 3) i.1 j.1 i.2 j.2

theorem block_row (f : Fin 4 → ι → ZMod m) (i j : Fin 4) (x : ι) :
    ∑ t, array f (i,x) (j,t) = rowTotals (fun k => ∑ t, f k t) i j := by
  have hp (g : ι → ZMod m) (k : ι) : ∑ t, pos g k t = ∑ t, g t :=
    Equiv.sum_comp (Equiv.addRight k) g
  have hr (g : ι → ZMod m) (k : ι) : ∑ t, rev g k t = ∑ t, g t :=
    (Equiv.subLeft k).sum_comp g
  fin_cases i <;> fin_cases j <;> simp [array,blocks,rowTotals,hp,hr,Matrix.of_apply]

theorem array_gram (f : Fin 4 → ι → ZMod m) (i j : Fin 4) (x y : ι) :
    ∑ z, array f (i,x) z * array f (j,y) z =
      if i=j then ∑ k, corr (f k) (f k) (x-y) else 0 := by
  rw [Fintype.sum_prod_type]
  change (∑ l, dot (blocks _ _ _ _ x i l) (blocks _ _ _ _ y j l)) = _
  split_ifs with e
  · subst j; rw [diagonal, Fin.sum_univ_four]
  · apply cross; exact e

/-- The four-periodic-autocorrelation criterion over an arbitrary modulus. -/
theorem construct {a b c d : ι → ZMod m}
    (ha : IsSign a) (hb : IsSign b) (hc : IsSign c) (hd : IsSign d)
    (h : ∀ s : ι, s ≠ 0 → corr a a s + corr b b s + corr c c s + corr d d s = 0) :
    HasMH m (4*Fintype.card ι) := by
  classical
  let H : Matrix (Fin 4 × ι) (Fin 4 × ι) (ZMod m) :=
    fun i j => blocks a b c d i.2 i.1 j.1 j.2
  have hH : IsMH H := by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩
      exact blocks_sign ha hb hc hd i j x y
    · rintro ⟨i,x⟩ ⟨j,y⟩ hij
      rw [Fintype.sum_prod_type]
      change ∑ l, dot (blocks _ _ _ _ x i l) (blocks _ _ _ _ y j l) = 0
      by_cases e : i=j
      · subst j
        rw [diagonal]
        apply h
        intro hxy
        exact hij (by rw [sub_eq_zero.mp hxy])
      · exact cross _ _ _ _ i j e x y
  simpa using hasMH_of_fintype hH

/-- The two-by-two circulant array for a pair of complementary sign
functions on a finite abelian group. -/
theorem construct_pair {a b : ι → ZMod m} (ha : IsSign a) (hb : IsSign b)
    (h : ∀ s : ι, s ≠ 0 → corr a a s + corr b b s = 0) :
    HasMH m (2*Fintype.card ι) := by
  classical
  let block (x : ι) : Fin 2 → Fin 2 → (ι → ZMod m) :=
    ![![pos a x, rev b x], ![-rev b x, pos a x]]
  let H : Matrix (Fin 2 × ι) (Fin 2 × ι) (ZMod m) :=
    fun i j => block i.2 i.1 j.1 j.2
  have hH : IsMH H := by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩
      fin_cases i <;> fin_cases j <;> first
        | exact ha _
        | exact hb _
        | exact neg_sign hb _
    · rintro ⟨i,x⟩ ⟨j,y⟩ hxy
      rw [Fintype.sum_prod_type]
      change (∑ l, dot (block x i l) (block y j l)) = 0
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two,block,dot_neg_left,dot_neg_right,dot_pp,dot_rr,
          dot_pr,dot_rp,conv_swap b a,add_comm] <;>
        exact h _ (fun he => hxy (Prod.ext rfl (sub_eq_zero.mp he).symm))
  simpa using hasMH_of_fintype hH

/-- In a finite cyclic word, a set bit supplies the entry minus one. -/
def maskWord {n m : ℕ} (mask : ℕ) (x : Fin n) : ZMod m :=
  if mask.testBit x.val then -1 else 1

/-- The finite criterion for four bit-encoded words. -/
def Complementary (m n a b c d : ℕ) [NeZero n] : Prop :=
  ∀ s : Fin n, s ≠ 0 →
    corr (maskWord a) (maskWord a) s + corr (maskWord b) (maskWord b) s +
    corr (maskWord c) (maskWord c) s + corr (maskWord d) (maskWord d) s = (0 : ZMod m)

instance (m n a b c d : ℕ) [NeZero n] : Decidable (Complementary m n a b c d) :=
  inferInstanceAs (Decidable (∀ s : Fin n, s ≠ 0 → _))

/-- A certificate may prove the periodic autocorrelations by kernel computation. -/
theorem of_masks {m n : ℕ} [NeZero n] (a b c d : ℕ)
    (h : Complementary m n a b c d) : HasMH m (4*n) := by
  have sign (k : ℕ) : IsSign (maskWord (m:=m) (n:=n) k) := by
    intro x
    cases he : k.testBit x.val <;> simp [maskWord,he]
  simpa using construct (sign a) (sign b) (sign c) (sign d) h

#print axioms of_masks
#print axioms construct
#print axioms construct_pair

end HadamardGoethalsSeidel
