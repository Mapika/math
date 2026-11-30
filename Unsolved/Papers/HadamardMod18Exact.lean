import Unsolved.Papers.HadamardMod18Obstruction34
import Unsolved.Papers.HadamardMod18Step
import Unsolved.Papers.HadamardMod18Johnson
import Unsolved.Papers.HadamardMod18Period71
import Unsolved.Papers.HadamardMod18Design70
import Unsolved.Papers.HadamardModEighteen
import Unsolved.Papers.HadamardMod128

/-!
STATUS: PARTIAL

# Exact order spectrum at eighteen

The 109-point design and the seeds 70, 106, 142 cover the entire missing
positive progression. The order-34 integer Gram obstruction supplies
the last exception. At even orders the same condition holds modulo nine.
-/

namespace HadamardMod18Exact
open HadamardModular
open scoped BigOperators

private theorem reduce {m k n : ℕ} (hd : k ∣ m) (h : HasMH m n) : HasMH k n := by
  obtain ⟨H,hs,hg⟩ := (hasMH_iff_integer m n).mp h
  exact (hasMH_iff_integer k n).mpr ⟨H,hs,fun i j => (hg i j).of_dvd (by exact_mod_cast hd)⟩

/-- Three seeds represent all eligible residue classes modulo 108. -/
theorem seven {n : ℕ} (hn : n%36=34) (hl : 70≤n) : HasMH 18 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 178≤n
    · have hi := ih (n-108) (by omega) (by omega) (by omega)
      have hz : ((n-108 : ℕ):ZMod 18)=16 :=
        (ZMod.natCast_eq_natCast_iff _ 16 18).mpr (show (n-108)%18=16 by omega)
      simpa only [Nat.sub_add_cancel (show 108≤n by omega)] using
        HadamardMod18Step.step (Or.inr rfl) hz hi
    · have alt : n=70 ∨ n=106 ∨ n=142 := by omega
      rcases alt with rfl|rfl|rfl
      · exact HadamardMod18Design70.order70
      · exact HadamardMod18Johnson.order106
      · exact HadamardMod18Period71.order142

theorem order178 : HasMH 18 178 := seven (by decide) (by decide)

private theorem necessary_even {n : ℕ} (hn : 1<n) (h : HasMH 18 n) : Even n := by
  obtain ⟨A,ha⟩ := reduce (by decide : 2∣18) h
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hs (r t : Fin n) : A r t = 1 := (ha.sign r t).elim id (fun e => e.trans (by decide))
  have hz := ha.orthogonal i j (by intro e; have := congrArg Fin.val e; simp [i,j] at this)
  simp [hs] at hz
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff n 2).mp hz)

/-- Below the modulus the integer off-diagonal dots vanish outright. -/
private theorem small {n : ℕ} (hl : 3≤n) (hu : n<18) (h : HasMH 18 n) : 4∣n := by
  obtain ⟨A, hs, hg⟩ := (hasMH_iff_integer 18 n).mp h
  apply HadamardMod128.four_dvd_of_three_rows (m:=0) (dvd_zero _) hl
  refine (hasMH_iff_integer 0 n).mpr ⟨A, hs, fun i j => ?_⟩
  by_cases hij : i=j
  · subst j
    have he k : A i k * A i k = 1 := by rcases hs i k with e|e <;> rw [e] <;> norm_num
    simp [Matrix.mul_apply,he]
  · have e := hg i j
    simp only [if_neg hij] at e ⊢
    let a := (A*A.transpose) i j
    have side (k) : -1 ≤ A i k * A j k ∧ A i k * A j k ≤ 1 := by
      rcases hs i k with e|e <;> rcases hs j k with h|h <;> rw [e,h] <;> decide
    have l : -(n:ℤ) ≤ a := by
      simpa [a,Matrix.mul_apply] using (Finset.sum_le_sum (s:=Finset.univ) (fun k _ => (side k).1))
    have u : a ≤ (n:ℤ) := by
      simpa [a,Matrix.mul_apply] using (Finset.sum_le_sum (s:=Finset.univ) (fun k _ => (side k).2))
    change a ≡ 0 [ZMOD 18] at e
    have eq : a = 0 := by change a%18=0 at e; omega
    rw [show (A*A.transpose) i j=a from rfl, eq]

/-- The two infinite classes already fail at every order, and 10 and 14
are too small for a nonzero multiple of 18 to occur in a dot product. -/
theorem spectrum_except_34 {n : ℕ} (h34 : n≠34) :
    HasMH 18 n ↔ n=1 ∨ (Even n ∧ n%36≠6 ∧ n%36≠30 ∧ n≠10 ∧ n≠14) := by
  constructor
  · intro H
    by_cases he : n=1
    · exact Or.inl he
    right
    have ev : Even n := by
      by_cases h0 : n=0
      · simp [h0]
      · exact necessary_even (by omega) H
    refine ⟨ev, fun h => HadamardModEighteen.excluded (by decide : 9∣18) (Or.inl h) H,
      fun h => HadamardModEighteen.excluded (by decide : 9∣18) (Or.inr h) H, ?_, ?_⟩
    · rintro rfl; exact (by decide : ¬4∣10) (small (by decide) (by decide) H)
    · rintro rfl; exact (by decide : ¬4∣14) (small (by decide) (by decide) H)
  · rintro (rfl|⟨ev,h6,h30,h10,h14⟩)
    · exact ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, fun i j e => (e (Subsingleton.elim i j)).elim⟩
    by_cases hf : 4∣n
    · exact reduce (by decide : 18∣36) (HadamardModThirtySix.all_multiples_of_four _ hf)
    obtain ⟨k,hk⟩ := ev
    by_cases h2 : n=2
    · simpa [h2] using HadamardEvenSeed.order_two 18
    by_cases h7 : n%9=7
    · apply seven <;> omega
    · apply HadamardModEighteen.even_nonseven (by omega) ⟨k,hk⟩ h7
      omega

theorem spectrum_of_not_order_34 (h : ¬ HasMH 18 34) (n : ℕ) :
    HasMH 18 n ↔ n=1 ∨ (Even n ∧ n%36≠6 ∧ n%36≠30 ∧ n≠10 ∧ n≠14 ∧ n≠34) := by
  by_cases e : n=34
  · subst n; simp [h]
  · simpa [e] using spectrum_except_34 e

theorem spectrum_from_35 {n : ℕ} (h : 35≤n) :
    HasMH 18 n ↔ Even n ∧ n%36≠6 ∧ n%36≠30 := by
  simpa [show n≠1 by omega, show n≠10 by omega, show n≠14 by omega] using
    spectrum_except_34 (show n≠34 by omega)

/-- All orders at modulus eighteen, including the empty matrix of order zero. -/
theorem spectrum (n : ℕ) : HasMH 18 n ↔
    n=1 ∨ (Even n ∧ n%36≠6 ∧ n%36≠30 ∧ n≠10 ∧ n≠14 ∧ n≠34) :=
  spectrum_of_not_order_34 HadamardMod18Obstruction34.not_order34 n

/-- At even orders the same exact spectrum holds at modulus nine. -/
theorem even_spectrum_nine (n : ℕ) (he : Even n) : HasMH 9 n ↔
    n%36≠6 ∧ n%36≠30 ∧ n≠10 ∧ n≠14 ∧ n≠34 := by
  have same : HasMH 9 n ↔ HasMH 18 n := ⟨
    HadamardPrimePowerAsymptotic.even_modulus_lift (m:=9) (by decide) he,
    reduce (by decide : 9∣18)⟩
  have ne : n ≠ 1 := by obtain ⟨k,hk⟩ := he; omega
  simpa [ne,he] using same.trans (spectrum n)

/-- Entrywise integer formulation of the complete spectrum at modulus eighteen. -/
theorem integer_spectrum (n : ℕ) :
    (∃ H : Matrix (Fin n) (Fin n) ℤ, (∀ i j, H i j=1 ∨ H i j= -1) ∧
      ∀ i j, (H*H.transpose) i j ≡ (if i=j then (n : ℤ) else 0) [ZMOD 18]) ↔
    n=1 ∨ (Even n ∧ n%36≠6 ∧ n%36≠30 ∧ n≠10 ∧ n≠14 ∧ n≠34) :=
  (hasMH_iff_integer 18 n).symm.trans (spectrum n)

#print axioms integer_spectrum
#print axioms spectrum
#print axioms even_spectrum_nine
#print axioms seven
#print axioms spectrum_except_34
#print axioms spectrum_from_35
#print axioms spectrum_of_not_order_34

end HadamardMod18Exact
