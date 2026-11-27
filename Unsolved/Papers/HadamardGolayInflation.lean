import Unsolved.Papers.HadamardOddInflation

/-!
# Inflating a Golay doubling over an odd coordinate

In the classical doubling of a complementary pair, copy the second layer
onto every nonzero position of a group of size two modulo the modulus.
The two nonzero-shift exceptions cancel. This changes the residue of the
order by a factor of two and can preserve an odd group size.
-/

namespace HadamardGolayInflation
open HadamardGoethalsSeidel HadamardModular
open scoped BigOperators

/-- Inflate a complementary sign pair, retaining cancellation at all nonzero shifts. -/
theorem double_pair {G V : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup V] [Fintype V]
    {m : ℕ} (hv : (Fintype.card V : ZMod m) = 2)
    {a b : G → ZMod m} (ha : IsSign a) (hb : IsSign b)
    (hc : ∀ s : G, s ≠ 0 → corr a a s + corr b b s = 0) :
    ∃ c d : G × V → ZMod m, IsSign c ∧ IsSign d ∧
      ∀ s, s ≠ 0 → corr c c s + corr d d s = 0 := by
  classical
  let δ (j : V) : ZMod m := if j = 0 then 1 else 0
  let c (z : G × V) := a z.1 * δ z.2 + b z.1 * (1 - δ z.2)
  let d (z : G × V) := a z.1 * δ z.2 - b z.1 * (1 - δ z.2)
  refine ⟨c, d, ?_, ?_, ?_⟩
  · rintro ⟨x,j⟩
    by_cases h : j = 0
    · simpa [c,δ,h] using ha x
    · simpa [c,δ,h] using hb x
  · rintro ⟨x,j⟩
    by_cases h : j = 0
    · simpa [d,δ,h] using ha x
    · rcases hb x with hx|hx <;> simp [d,δ,h,hx]
  · have mass : ∑ j : V, δ j = 1 := by simp [δ]
    have shifted (v : V) : ∑ j : V, δ (j+v) = 1 :=
      (Equiv.sum_comp (Equiv.addRight v) δ).trans mass
    have intersect (v : V) : ∑ j : V, δ j * δ (j+v) = δ v := by
      rw [Finset.sum_eq_single (0 : V)]
      · simp [δ]
      · intro j _ hj
        simp [δ,hj]
      · simp
    have outside (v : V) : ∑ j : V, (1-δ j)*(1-δ (j+v)) = δ v := calc
      _ = ∑ j : V, (1 - δ j - δ (j+v) + δ j * δ (j+v)) := by
        apply Finset.sum_congr rfl
        intros; ring
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, mass, shifted, intersect, hv]
        ring
    rintro ⟨s,v⟩ h
    have slice (x : G) :
        ∑ j : V, (c (x,j)*c (x+s,j+v) + d (x,j)*d (x+s,j+v)) =
        (2*δ v) * (a x*a (x+s) + b x*b (x+s)) := calc
      _ = ∑ j : V, (2*(a x*a (x+s))*(δ j*δ (j+v)) +
                     2*(b x*b (x+s))*((1-δ j)*(1-δ (j+v)))) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [c,d]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, intersect, outside]; ring
    change (∑ t : G × V, c t*c (t+(s,v))) + (∑ t : G × V, d t*d (t+(s,v))) = 0
    rw [← Finset.sum_add_distrib, Fintype.sum_prod_type]
    change ∑ x : G, (∑ j : V, (c (x,j) * c (x+s,j+v) + d (x,j) * d (x+s,j+v))) = 0
    simp_rw [slice]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    by_cases hz : v = 0
    · have hs : s ≠ 0 := by rintro rfl; exact h (by simp [hz])
      exact mul_eq_zero_of_right _ (hc s hs)
    · simp [δ,hz]

/-- From an inflated pair on p rows, obtain two orders with opposite
cofactor square classes at primes where two is a nonsquare. -/
theorem seeds_of_stripes {p : ℕ} [NeZero p] (ho : Odd p) (e : ℕ)
    (source : ∀ (q : ℕ) [NeZero q], (q : ZMod (p^e)) = 2 →
      ∃ a b : Fin p × Fin q → ZMod (p^e), IsSign a ∧ IsSign b ∧
        ∀ s, s ≠ 0 → corr a a s + corr b b s = 0) :
    (∃ t : ℕ, t ≡ 2 [MOD 4] ∧ t ≡ 4*p [MOD p^2] ∧ HasMH (p^e) t) ∧
    (∃ t : ℕ, t ≡ 2 [MOD 4] ∧ t ≡ 8*p [MOD p^2] ∧ HasMH (p^e) t) := by
  let q := p^2*p^e+2
  let : NeZero q := ⟨by dsimp [q]; omega⟩
  have hq : (q : ZMod (p^e)) = 2 := by simp [q]
  have hp2 : q ≡ 2 [MOD p^2] := by simp [q,Nat.ModEq]
  have hqo : Odd q := (ho.pow.mul ho.pow).add_even (by decide : Even 2)
  have twice {x : ℕ} (hx : Odd x) : 2*x ≡ 2 [MOD 4] := by
    obtain ⟨k,hk⟩ := hx
    change (2*x)%4 = 2
    omega
  obtain ⟨a,b,ha,hb,hc⟩ := source q hq
  obtain ⟨c,d,hc',hd',hcd⟩ := double_pair (V:=Fin q) (by simpa using hq) ha hb hc
  refine ⟨⟨2*(p*q),twice (ho.mul hqo),?_,?_⟩,
    ⟨2*((p*q)*q),twice ((ho.mul hqo).mul hqo),?_,?_⟩⟩
  · convert (hp2.mul_left p).mul_left 2 using 1
    ring
  · simpa only [Fintype.card_prod,Fintype.card_fin] using construct_pair ha hb hc
  · convert ((hp2.mul_left p).mul hp2).mul_left 2 using 1
    ring
  · simpa only [Fintype.card_prod,Fintype.card_fin] using construct_pair hc' hd' hcd

/-- Both valuation-one classes for all powers of five. -/
theorem five_seeds (e : ℕ) :
    (∃ t : ℕ, t ≡ 2 [MOD 4] ∧ t ≡ 20 [MOD 25] ∧ HasMH (5^e) t) ∧
    (∃ t : ℕ, t ≡ 2 [MOD 4] ∧ t ≡ 40 [MOD 25] ∧ HasMH (5^e) t) :=
  seeds_of_stripes (p:=5) (by decide) e fun _ _ h => HadamardOddInflation.stripe_pair h

#print axioms double_pair
#print axioms five_seeds
end HadamardGolayInflation
