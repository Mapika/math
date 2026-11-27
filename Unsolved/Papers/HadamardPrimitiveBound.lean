import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Bounding the number of squarefree divisors in the primitive-element sieve

If a positive integer is divisible by eight, the factor at two compensates
for the only other prime below four. This yields the strict real inequality
needed for the Jacobi-sum estimate.
-/

namespace HadamardPrimitiveBound

open scoped BigOperators

private theorem four_pow_card_le_product (s : Finset ℕ) (h : ∀ p ∈ s, 4 ≤ p) :
    4^s.card ≤ ∏ p ∈ s, p := by
  simpa using Finset.prod_le_prod (s:=s) (f:=fun _ => 4) (g:=id) (by simp) h

private theorem four_pow_card_lt_twice_product (s : Finset ℕ) (h : ∀ p ∈ s, 3 ≤ p) :
    4^s.card < 2 * ∏ p ∈ s, p := by
  by_cases h3 : 3 ∈ s
  · let u := s.erase 3
    have h' : ∀ p ∈ u, 4 ≤ p := by
      intro p hp
      obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hp
      have := h p hs
      omega
    have hu := four_pow_card_le_product u h'
    have hpos : 0 < ∏ p ∈ u, p := zero_lt_one.trans_le <|
      le_trans (Nat.one_le_pow _ _ (by decide)) hu
    have he : s = insert 3 u := (Finset.insert_erase h3).symm
    rw [he, Finset.card_insert_of_notMem (by simp [u]), pow_succ,
      Finset.prod_insert (by simp [u])]
    omega
  · have hu := four_pow_card_le_product s (fun p hp => by
      have := h p hp
      have : p ≠ 3 := fun e => h3 (e ▸ hp)
      omega)
    have hpos : 0 < 4^s.card := by positivity
    omega

/-- Four to the number of distinct prime divisors is strictly below the
integer itself as soon as the integer is a positive multiple of eight. -/
theorem four_pow_omega_lt {N : ℕ} (hN : 0 < N) (h8 : 8 ∣ N) :
    4 ^ N.primeFactors.card < N := by
  obtain ⟨m, rfl⟩ := h8
  have hm : 0 < m := by omega
  let s := m.primeFactors.erase 2
  have hsmall : ∀ p ∈ s, 3 ≤ p := by
    intro p hp
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hp
    have := (Nat.prime_of_mem_primeFactors hs).two_le
    omega
  have hpow := four_pow_card_lt_twice_product s hsmall
  have hf : (8*m).primeFactors = insert 2 s := by
    rw [Nat.primeFactors_mul (by decide) hm.ne']
    have hpf : Nat.primeFactors 8 = {2} :=
      Nat.primeFactors_prime_pow (by decide : 3 ≠ 0) Nat.prime_two
    rw [hpf, Finset.singleton_union]
    ext x
    by_cases hx : x = 2 <;> simp [s, hx]
  have hd := Finset.prod_dvd_prod_of_subset s m.primeFactors (fun p => p)
    (Finset.erase_subset 2 m.primeFactors)
  have hprod := Nat.le_of_dvd hm (hd.trans (Nat.prod_primeFactors_dvd m))
  rw [hf,Finset.card_insert_of_notMem (by simp [s]),pow_succ]
  omega

private theorem three_four_le {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) :
    3*4^s.card ≤ 8*∏ p ∈ s,p := by
  let a := s.erase 2
  let b := a.erase 3
  have big := four_pow_card_le_product b (by
    intro p h
    obtain ⟨h3,h'⟩ := Finset.mem_erase.mp h
    obtain ⟨h2,hs⟩ := Finset.mem_erase.mp h'
    have := (hp p hs).two_le
    omega)
  by_cases h2 : 2 ∈ s <;> by_cases h3 : 3 ∈ a
  · have es : s=insert 2 a := (Finset.insert_erase h2).symm
    have ea : a=insert 3 b := (Finset.insert_erase h3).symm
    rw [es,Finset.card_insert_of_notMem (by simp [a]),Finset.prod_insert (by simp [a]),
      ea,Finset.card_insert_of_notMem (by simp [b]),Finset.prod_insert (by simp [b]),pow_succ,pow_succ]
    omega
  · have es : s=insert 2 a := (Finset.insert_erase h2).symm
    have ea : b=a := Finset.erase_eq_of_notMem h3
    rw [ea] at big
    rw [es,Finset.card_insert_of_notMem (by simp [a]),Finset.prod_insert (by simp [a]),pow_succ]
    omega
  · have es : a=s := Finset.erase_eq_of_notMem h2
    have ea : a=insert 3 b := (Finset.insert_erase h3).symm
    rw [← es,ea,Finset.card_insert_of_notMem (by simp [b]),Finset.prod_insert (by simp [b]),pow_succ]
    omega
  · have es : a=s := Finset.erase_eq_of_notMem h2
    have ea : b=a := Finset.erase_eq_of_notMem h3
    rw [ea,es] at big
    omega

/-- Only the primes two and three cost a factor in comparison with four.
Any prime at least eleven absorbs the entire deficit. -/
theorem four_pow_omega_large {N : ℕ} (hN : 256<N) : 4^N.primeFactors.card<N := by
  classical
  by_cases small : ∀ p∈N.primeFactors, p<11
  · have ss : N.primeFactors ⊆ {2,3,5,7} := by
      intro p hp
      have lt := small p hp
      have prime := Nat.prime_of_mem_primeFactors hp
      interval_cases p <;> first | decide | (exfalso; revert prime; decide)
    have sz := Finset.card_le_card ss
    have card : ({2,3,5,7}:Finset ℕ).card=4 := by decide
    have le := Nat.pow_le_pow_right (by decide : 0<4) (sz.trans_eq card)
    omega
  · push Not at small
    obtain ⟨p,hp,h11⟩ := small
    let s := N.primeFactors.erase p
    have hk := three_four_le (s:=s) (fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h))
    have eq : N.primeFactors = insert p s := (Finset.insert_erase hp).symm
    have le := Nat.le_of_dvd (by omega : 0<N) (Nat.prod_primeFactors_dvd N)
    rw [eq,Finset.prod_insert (by simp [s])] at le
    rw [eq,Finset.card_insert_of_notMem (by simp [s]),pow_succ]
    have lp := Nat.mul_le_mul_right (∏ p ∈ s,p) h11
    have pos : 0<4^s.card := by positivity
    omega

/-- The bound with the real square root at the field order. -/
theorem mul_sqrt_lt_of_four_pow {N : ℕ} (hpow : 4^N.primeFactors.card<N) :
    (2 : ℝ)^N.primeFactors.card * Real.sqrt ((N : ℝ) + 1) < (N : ℝ) := by
  have hnat : 4^N.primeFactors.card + 1 ≤ N := hpow
  have hreal : (4:ℝ)^N.primeFactors.card + 1 ≤ (N:ℝ) := by exact_mod_cast hnat
  have hs := Real.sq_sqrt (show 0 ≤ (N:ℝ)+1 by positivity)
  have he : ((2:ℝ)^N.primeFactors.card)^2 = (4:ℝ)^N.primeFactors.card := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hprod : ((2:ℝ)^N.primeFactors.card * Real.sqrt ((N:ℝ)+1))^2 < (N:ℝ)^2 := by
    rw [mul_pow,he,hs]
    nlinarith [mul_nonneg (sub_nonneg.mpr hreal) (show 0 ≤ (N:ℝ)+1 by positivity)]
  nlinarith [show (0:ℝ) ≤ N by positivity, sq_nonneg
    ((N:ℝ) - (2:ℝ)^N.primeFactors.card * Real.sqrt ((N:ℝ)+1))]

theorem mul_sqrt_lt {N : ℕ} (hN : 0 < N) (h8 : 8 ∣ N) :
    (2 : ℝ)^N.primeFactors.card * Real.sqrt ((N : ℝ) + 1) < (N : ℝ) :=
  mul_sqrt_lt_of_four_pow (four_pow_omega_lt hN h8)

#print axioms four_pow_omega_large
#print axioms four_pow_omega_lt
#print axioms mul_sqrt_lt

end HadamardPrimitiveBound
