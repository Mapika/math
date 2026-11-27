import Unsolved.Papers.HadamardEightAsymptotic
import Unsolved.Papers.HadamardPaleyUnitSeed

/-!
# Four-divisible orders at arbitrary fixed moduli from square-order T-matrices

Dirichlet's theorem chooses the square-order T-matrix prime and the
Paley prime independently. The two Paley types handle the prime three.
The published matrix input is expressed as ordinary starter orders.
-/
namespace HadamardAllModuli
open HadamardModular

/-- The ordinary orders supplied by the square-order T-matrices and the
four developed Paley blocks. Here e=2 denotes type II and e=4 type I. -/
def SquarePaleyOrders : Prop := ∀ q p e b : ℕ,
  q.Prime → q%8=3 → p.Prime → (e=2 ∨ e=4) → Odd b → p+1=e*b → HasMH 0 (4*(q^2*b))

/-- The two auxiliary primes produce arbitrarily large odd quarter-orders
in every progression containing an odd integer. -/
theorem parameters {D z : ℕ} (hD : 0<D) (oz : Odd z) (bound : ℕ) :
    ∃ q p e b : ℕ, q.Prime ∧ q%8=3 ∧ p.Prime ∧ (e=2 ∨ e=4) ∧ Odd b ∧
      p+1=e*b ∧ bound<q^2*b ∧ q^2*b≡z [MOD D] := by
  obtain ⟨j,d,nd,fac⟩ := Nat.exists_eq_pow_mul_and_not_dvd hD.ne' 2 (by decide)
  have od : Odd d := Nat.not_even_iff_odd.mp (fun h => nd (even_iff_two_dvd.mp h))
  have dp : 0<d := by obtain ⟨k,hk⟩ := od; omega
  have zp : 0<z := by obtain ⟨k,hk⟩ := oz; omega
  obtain ⟨e,x,he,xp,xc,ex⟩ := HadamardPaleyUnitSeed.adjust dp zp
  have ep : 0<e := by omega
  let y0 := Nat.chineseRemainder ((Nat.coprime_two_left.mpr od).pow_left 3) 3 x
  let y : ℕ := y0.val
  have y8 : y%8=3 := y0.property.1
  have yx : y≡x [MOD d] := y0.property.2
  have yp : 0<y := by omega
  have oy : Odd y := Nat.odd_iff.mpr (by omega)
  have up {t : ℕ} (odd : Odd t) (cop : t.Coprime d) : t.Coprime (8*D) := by
    rw [fac]
    have co := Nat.coprime_two_right.mpr odd
    exact (co.pow_right 3).mul_right ((co.pow_right j).mul_right cop)
  have yc := up oy (yx.gcd_eq.trans xc)
  let b0 := z*y^2
  have bpos : 0<b0 := Nat.mul_pos zp (pow_pos yp 2)
  have ob : Odd b0 := oz.mul oy.pow
  have epos := Nat.mul_pos ep bpos
  have ex0 := Nat.mul_pos ep (Nat.mul_pos zp (pow_pos xp 2))
  have diff : e*b0-1≡e*(z*x^2)-1 [MOD d] :=
    (((yx.pow 2).mul_left z).mul_left e).sub_right epos ex0
  have oddpred : Odd (e*b0-1) := by rcases he with h|h <;> rw [h] <;> exact Nat.odd_iff.mpr (by omega)
  have ec := up oddpred (diff.gcd_eq.trans ex)
  let L := 8*D
  have lp : 0<L := by dsimp [L]; positivity
  let : NeZero L := ⟨lp.ne'⟩
  let Y := ZMod.unitOfCoprime y yc
  obtain ⟨q,qbig,qp,hq⟩ := Nat.forall_exists_prime_gt_and_eq_mod Y⁻¹.isUnit (bound+2)
  have inv : q*y≡1 [MOD L] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast; rw [hq]
    exact Y.inv_mul
  have q8 : q%8=3 := by
    have eq : (q*y)%8=1 := inv.of_mul_right D
    rw [Nat.mul_mod,y8] at eq
    omega
  have ce : (e*b0-1).Coprime e := by
    rcases he with rfl|rfl
    · exact Nat.coprime_two_right.mpr oddpred
    · exact (Nat.coprime_two_right.mpr oddpred).pow_right 2
  obtain ⟨p,pbig,pp,modp⟩ := Nat.forall_exists_prime_gt_and_modEq (e*b0+2)
    (by positivity : e*L≠0) (ce.mul_right ec)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (show e*b0-1≤p by omega)).mp modp.symm
  let b := b0+L*t
  have pb : p+1=e*b := calc
    p+1 = e*b0 + (e*L)*t := by omega
    _ = e*b := by dsimp only [b]; ring
  have bb : b≡b0 [MOD L] := by simp [b,Nat.ModEq]
  have ob' : Odd b := by
    have eq2 : b%2=b0%2 := bb.of_dvd (show 2∣L by dsimp [L]; omega)
    exact Nat.odd_iff.mpr (Eq.trans eq2 (Nat.odd_iff.mp ob))
  have eq : q^2*b≡z [MOD L] := calc
    q^2*b ≡ q^2*b0 [MOD L] := bb.mul_left _
    _ = z*(q*y)^2 := by dsimp [b0]; ring
    _ ≡ z*1^2 [MOD L] := (inv.pow 2).mul_left z
    _ = z := by simp
  have lb : q≤q^2*b := by
    have bp : 0<b := by dsimp [b]; omega
    calc q ≤ q*q := Nat.le_mul_of_pos_left q (by omega)
         _ ≤ q^2*b := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ bp
  exact ⟨q,p,e,b,qp,q8,pp,he,ob',pb,by omega,eq.of_mul_left 8⟩

theorem ordinary_starters (known : SquarePaleyOrders) {D z : ℕ} (hD : 0<D)
    (oz : Odd z) (bound : ℕ) : ∃ k : ℕ, bound<k ∧ k≡z [MOD D] ∧ HasMH 0 (4*k) := by
  obtain ⟨q,p,e,b,qp,q8,pp,he,ob,pb,big,eq⟩ := parameters hD oz bound
  exact ⟨q^2*b,big,eq,known q p e b qp q8 pp he ob pb⟩

/-- Every progression of quarter-orders contains arbitrarily large ordinary orders. -/
theorem ordinary_progression (known : SquarePaleyOrders) {D : ℕ} (hD : 0<D)
    (r bound : ℕ) : ∃ k : ℕ, bound<k ∧ k≡r [MOD D] ∧ HasMH 0 (4*k) := by
  obtain ⟨a,z,nd,fac⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show r+D≠0 by omega) 2 (by decide)
  have oz : Odd z := Nat.not_even_iff_odd.mp (fun h => nd (even_iff_two_dvd.mp h))
  obtain ⟨k,big,eq,hk⟩ := ordinary_starters known hD oz bound
  have pos : 0<2^a := by positivity
  refine ⟨2^a*k,big.trans_le (Nat.le_mul_of_pos_left k pos),?_,?_⟩
  · calc
      2^a*k ≡ 2^a*z [MOD D] := eq.mul_left _
      _ = r+D := fac.symm
      _ ≡ r [MOD D] := by simp [Nat.ModEq]
  · have scaled := binary_lift hk a
    simpa only [Nat.mul_zero,show 2^a*(4*k)=4*(2^a*k) by ring] using scaled

/-- The integer-matrix conclusion from the classical block construction. -/
theorem integer_matrices (known : SquarePaleyOrders) {M : ℕ} (hm : 0<M) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → 4∣n →
      ∃ H : Matrix (Fin n) (Fin n) ℤ, (∀ i j,H i j=1 ∨ H i j= -1) ∧
        ∀ i j,(H*H.transpose) i j ≡ (if i=j then (n:ℤ) else 0) [ZMOD M] := by
  simpa only [hasMH_iff_integer] using HadamardEightAsymptotic.four_of_odd_starters hm
    (fun d z oz bound => ordinary_starters known (by positivity) oz bound)

#print axioms parameters
#print axioms ordinary_starters
#print axioms ordinary_progression
#print axioms integer_matrices
end HadamardAllModuli
