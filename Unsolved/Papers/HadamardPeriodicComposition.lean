import Unsolved.Papers.HadamardGoethalsSeidel

/-!
# Periodic four-word composition

This is the autocorrelation argument behind the Cooper–Wallis construction.
At each position a T-sequence chooses one signed row of a four-word array.
Orthogonality of those rows under shifts leaves only the cyclic autocorrelation
of the T-sequence. This form also works over a residue ring.
-/

namespace HadamardPeriodicComposition
open HadamardGoethalsSeidel HadamardModular
open scoped BigOperators

theorem construct {m t w : ℕ} [NeZero t] [NeZero w] (tag : Fin t → Fin 4)
    (sign : Fin t → ZMod m) (B : Fin 4 → Fin 4 → Fin w → ZMod m)
    (hs : IsSign sign) (hb : ∀ k j, IsSign (B k j))
    (ht : ∀ s : Fin t, s ≠ 0 → ∑ i, (if tag i = tag (i+s) then sign i * sign (i+s) else 0) = 0)
    (hw : ∀ s : Fin w, ∀ a b, (∑ k, ∑ j, B a k j * B b k (j+s)) =
      if s=0 ∧ a=b then ((4*w : ℕ) : ZMod m) else (0 : ZMod m)) :
    HasMH m (4*(t*w)) := by
  let f (k : Fin 4) (p : Fin t × Fin w) := sign p.1 * B (tag p.1) k p.2
  have sgn (k : Fin 4) : IsSign (f k) := by
    intro p
    rcases hs p.1 with e|e <;> rcases hb (tag p.1) k p.2 with d|d <;> simp [f,e,d]
  have hh (s : Fin t × Fin w) (hne : s ≠ 0) : ∑ k, corr (f k) (f k) s = 0 := by
    rcases s with ⟨u,v⟩
    simp only [corr, Fintype.sum_prod_type, f, Prod.fst_add, Prod.snd_add]
    rw [Finset.sum_comm]
    have combine (i : Fin t) : (∑ k, ∑ j : Fin w,
          sign i * B (tag i) k j * (sign (i+u) * B (tag (i+u)) k (j+v))) =
        (sign i * sign (i+u)) * (if v=0 ∧ tag i=tag (i+u) then ((4*w : ℕ) : ZMod m) else (0 : ZMod m)) := by
      rw [← hw, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro _ _
      ring
    simp_rw [combine]
    by_cases e : v=0
    · subst v
      have hnu : u≠0 := fun e => hne (by rw [e]; rfl)
      simpa [mul_ite, Finset.sum_mul, ite_mul] using
        congrArg (fun x : ZMod m => x * (4*w : ℕ)) (ht u hnu)
    · simp [e]
  have H := HadamardGoethalsSeidel.construct (sgn 0) (sgn 1) (sgn 2) (sgn 3)
    (fun s h => by simpa only [Fin.sum_univ_four] using hh s h)
  simpa using H

/-- Two bits specify the selected input row at one cyclic position. -/
def tagAt {t : ℕ} (classes : ℕ) (i : Fin t) : Fin 4 :=
  ⟨(classes >>> (2*i.val)) % 4, Nat.mod_lt _ (by decide)⟩

/-- Quaternion signs for four packed Williamson words. -/
def qword {w m : ℕ} (words : Fin 4 → ℕ) (a k : Fin 4) (j : Fin w) : ZMod m :=
  rowTotals (fun r => maskWord (words r) j) a k

private theorem word_sign {t m : ℕ} (bits : ℕ) : IsSign (maskWord (n:=t) (m:=m) bits) := by
  intro t
  unfold maskWord
  split <;> simp

private theorem neg_word {w m : ℕ} (bits : ℕ) (j : Fin w) :
    -maskWord (m:=m) bits j = 1 ∨ -maskWord (m:=m) bits j = -1 := by
  rcases word_sign (m:=m) bits j with h|h <;> simp [h]

private theorem qsign {w m : ℕ} (words : Fin 4 → ℕ) (a k : Fin 4) :
    IsSign (qword (w:=w) (m:=m) words a k) := by
  intro j
  fin_cases a <;> fin_cases k <;> first
    | exact word_sign (m:=m) _ j
    | exact neg_word (m:=m) _ j

/-- The two small lists of correlations suffice at all their product orders. -/
theorem of_codes {m t w : ℕ} [NeZero t] [NeZero w] (classes negative : ℕ) (words : Fin 4 → ℕ)
    (ht : ∀ s : Fin t, s ≠ 0 → (∑ i, if tagAt classes i = tagAt classes (i+s)
      then maskWord negative i * maskWord negative (i+s) else (0 : ZMod m)) = 0)
    (hw : ∀ s : Fin w, ∀ a b : Fin 4,
      (∑ k : Fin 4, ∑ j : Fin w, qword words a k j * qword words b k (j+s)) =
      if s=0 ∧ a=b then ((4*w : ℕ) : ZMod m) else 0) : HasMH m (4*(t*w)) :=
  construct (tagAt classes) (maskWord negative) (qword words) (word_sign _) (qsign words) ht hw

private theorem symmetric_corr {w m : ℕ} [NeZero w] (f g : Fin w → ZMod m)
    (hf : ∀ x, f (-x) = f x) (hg : ∀ x, g (-x) = g x) (s : Fin w) :
    corr f g s = corr g f s := by
  unfold corr
  rw [← (Equiv.subLeft (-s)).sum_comp (fun t => f t * g (t+s))]
  apply Finset.sum_congr rfl
  intro i _
  change f (-s-i) * g (-s-i+s) = g i * f (i+s)
  rw [show -s-i=-(i+s) by abel, show -(i+s)+s = -i by abel, hf, hg, mul_comm]

theorem williamson {w m : ℕ} [NeZero w] (words : Fin 4 → ℕ)
    (symm : ∀ k (s : Fin w), (words k).testBit (-s).val = (words k).testBit s.val)
    (diag : ∀ s : Fin w, (∑ k : Fin 4, corr (maskWord (words k)) (maskWord (words k)) s) =
      if s=0 then ((4*w : ℕ) : ZMod m) else 0) :
    ∀ s : Fin w, ∀ a b : Fin 4,
      (∑ k : Fin 4, ∑ j : Fin w, qword words a k j * qword words b k (j+s)) =
      if s=0 ∧ a=b then ((4*w : ℕ) : ZMod m) else 0 := by
  intro s a b
  have E (i j : Fin 4) : (∑ x : Fin w,
      maskWord (m:=m) (words i) x * maskWord (words j) (x+s)) =
      ∑ x : Fin w, maskWord (words j) x * maskWord (words i) (x+s) :=
    symmetric_corr _ _ (fun x => by simp only [maskWord,symm]) (fun x => by simp only [maskWord,symm]) s
  have D := diag s
  simp only [Fin.sum_univ_four,corr] at D
  push_cast at D
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_four, qword, rowTotals, Matrix.of_apply, Finset.sum_neg_distrib] <;>
    first | (convert D using 1 <;> abel) | (simp only [E 1 0,E 2 0,E 3 0,E 2 1,E 3 1,E 3 2]; abel)

#print axioms williamson
#print axioms of_codes
#print axioms construct
end HadamardPeriodicComposition
