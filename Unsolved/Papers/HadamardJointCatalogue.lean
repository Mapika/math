import Unsolved.Papers.HadamardJointCharacters

/-!
# Simultaneous arbitrary exponents from certified periodic Golay pairs

The nine positive primes below are the odd prime half-lengths in the repository's
integer pair certificates. This file uses their square-class characters and
a common action on the full modulus. See `docs/prime-powers.md`.
-/

namespace HadamardJointCatalogue
open HadamardModular HadamardLocalSigns HadamardGolayMixedMultiplier
open HadamardJointGolay HadamardJointCharacters

def known : List ℕ := [5,13,17,29,37,41,61,101,113]

private theorem known_prop {p : ℕ} (h : p∈known) :
    p.Prime ∧ Odd p ∧ p%4=1 := by
  exact (by decide +kernel : ∀ q∈known, q.Prime ∧ Odd q ∧ q%4=1) p h

private theorem known_pair {p : ℕ} (h : p∈known) : HasPair p := by
  by_cases old : p∈[13,29,37,61,101]
  · exact HadamardGolayData.known p old
  · apply HadamardGolayData.product_inputs
    simp_all [known]

/-- A row set may contain extra primes. In particular a full-rank row set
also certifies every modulus supported on a subset of those rows. -/
theorem spectrum_of_rows {K Q : ℕ} (hk : Odd K) (hq : Odd Q)
    (primes : ∀ p : ℕ, p.Prime → p∣Q → p%4=3)
    (rows cols : List ℕ) (listed : rows ⊆ known)
    (support : ∀ p : ℕ, p.Prime → p∣K → p∈rows)
    (allowed : ∀ r∈cols, r=2 ∨ (r∈known ∧ r∉rows))
    (full : spans rows cols=true) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH (K*Q) n ↔
      4∣n ∨ (Even n ∧ EvenValuations Q n) ∨ (Odd n ∧ IsSquare (n:ZMod (K*Q)))) := by
  have away {p : ℕ} (h : p∈known) : ¬p∣Q := by
    obtain ⟨pp,_,p4⟩ := known_prop h
    intro div
    have := primes p pp div
    omega
  have cov {p : ℕ} (h : p∈known) : Covered K Q p :=
    of_pair hk hq (known_prop h).2.1 ((known_prop h).1.coprime_iff_not_dvd.mpr (away h))
      (known_pair h)
  apply spectrum hk hq (Nat.coprime_of_dvd fun p hp h => away (listed (support p hp h)))
    primes (fun p hp h => cov (listed (support p hp h)))
  apply units_of_span hk rows cols support _ full
  intro r h
  rcases allowed r h with rfl|⟨cert,off⟩
  · exact ⟨Nat.coprime_two_left.mpr hk,two hk hq⟩
  · have pr := (known_prop cert).1
    exact ⟨pr.coprime_iff_not_dvd.mpr (fun div => off (support r pr div)),cov cert⟩

/-- The two distinguished exponents and all exponents on Q are independent. -/
theorem five_thirteen {Q : ℕ} (hq : Odd Q)
    (primes : ∀ p : ℕ, p.Prime → p∣Q → p%4=3) (a b : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH ((5^a*13^b)*Q) n ↔
      4∣n ∨ (Even n ∧ EvenValuations Q n) ∨
      (Odd n ∧ IsSquare (n:ZMod ((5^a*13^b)*Q)))) := by
  apply spectrum_of_rows (((by decide : Odd 5).pow).mul ((by decide : Odd 13).pow))
    hq primes [5,13] [2,17] (by decide) _ (by decide) (by decide +kernel)
  intro p hp div
  rcases hp.dvd_mul.mp div with h|h
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp (hp.dvd_of_dvd_pow h)
    simp [this]
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp (hp.dvd_of_dvd_pow h)
    simp [this]

/-- Each row lists primes and independent multipliers certifying their characters. -/
private def certificates : List (List ℕ × List ℕ) := [
  ([5,13,17,29,41], [2,37,61,101,113]),
  ([5,13,37,61,113], [2,17,29,41,101]),
  ([29,37,41,61,101], [2,5,13,17,113]),
  ([5,17,37,101,113], [2,13,29,41,61]),
  ([13,17,29,61,101], [2,5,37,41,113]),
  ([5,13,41,101,113], [2,17,29,37,61]),
  ([13,17,29,37,113], [2,5,41,61,101]),
  ([5,17,29,61,113], [2,13,37,41,101]),
  ([5,17,41,61,101], [2,13,29,37,113]),
  ([5,29,37,41,113], [2,13,17,61,101]),
  ([13,17,41,61,113], [2,5,29,37,101]),
  ([13,17,37,41], [2,5,29,61]),
  ([29,61,101,113], [2,5,17,41]),
  ([5,13,29,37,101], [2,17,41,61,113]),
  ([17,37,61], [2,5,13])]

private theorem checked : ∀ c ∈ certificates,
    (∀ p ∈ c.1, p ∈ known) ∧ (∀ r ∈ c.2, r=2 ∨ (r∈known ∧ r∉c.1)) ∧
    spans c.1 c.2=true := by decide +kernel

private theorem covers : ∀ p ∈ known, ∀ q ∈ known, ∀ r ∈ known,
    ∃ c ∈ certificates, p∈c.1 ∧ q∈c.1 ∧ r∈c.1 := by decide +kernel

/-- Every selection of three certified primes, with independent exponents,
and arbitrary powers of primes three modulo four on the complement. -/
theorem spectrum_three {p q r Q : ℕ} (hp : p∈known) (hq : q∈known) (hr : r∈known)
    (oddQ : Odd Q) (primes : ∀ t : ℕ, t.Prime → t∣Q → t%4=3) (a b d : ℕ) :
    let K := p^a*q^b*r^d
    ∃ B : ℕ, ∀ n : ℕ, B≤n → (HasMH (K*Q) n ↔
      4∣n ∨ (Even n ∧ EvenValuations Q n) ∨ (Odd n ∧ IsSquare (n:ZMod (K*Q)))) := by
  obtain ⟨c,hc,pc,qc,rc⟩ := covers p hp q hq r hr
  obtain ⟨listed,allowed,span⟩ := checked c hc
  apply spectrum_of_rows ((((known_prop hp).2.1.pow).mul (known_prop hq).2.1.pow).mul
    (known_prop hr).2.1.pow) oddQ primes c.1 c.2 listed _ allowed span
  intro t ht div
  have eq {x e : ℕ} (hx : x.Prime) (dx : t∣x^e) : t=x :=
    (Nat.prime_dvd_prime_iff_eq ht hx).mp (ht.dvd_of_dvd_pow dx)
  rcases ht.dvd_mul.mp div with h|h
  · rcases ht.dvd_mul.mp h with h|h
    · exact eq (known_prop hp).1 h ▸ pc
    · exact eq (known_prop hq).1 h ▸ qc
  · exact eq (known_prop hr).1 h ▸ rc

#print axioms spectrum_three
#print axioms spectrum_of_rows
#print axioms five_thirteen
end HadamardJointCatalogue
