import Unsolved.Papers.HadamardGolayPrimePowers
import Unsolved.Papers.HadamardPhaseMultiplication

/-!
# Multiplying even modular Hadamard orders by inflated periodic Golay pairs

A complementary pair on an abelian group gives two amicable sign matrices.
Inflation of an ordinary pair of length twice an odd number r therefore makes
r(m+2) an order multiplier at any odd modulus m.
-/

namespace HadamardGolayMixedMultiplier
open HadamardGoethalsSeidel HadamardMaskCheck HadamardModular
open scoped BigOperators

/-- Circulant and reverse-circulant rows give the two required Gram identities. -/
def phasePair {G : Type*} [AddCommGroup G] [Fintype G] {m : ℕ}
    {a b : G → ZMod m} (ha : IsSign a) (hb : IsSign b)
    (hc : ∀ s, s ≠ 0 → corr a a s + corr b b s = 0) :
    HadamardTwoBlockProjective.PhasePair m G := by
  refine ⟨fun i t => a (t+i),fun i t => b (i-t),fun _ _ => ha _,fun _ _ => hb _,?_,?_⟩
  · intro i j
    rw [← Equiv.sum_comp (Equiv.addRight (i-j)) (fun t => b (i-t)*a (t+j))]
    change (∑ t, a (t+i)*b (j-t))=∑ t, b (i-(t+(i-j)))*a (t+(i-j)+j)
    apply Finset.sum_congr rfl
    intro t _
    rw [mul_comm]
    congr 2 <;> abel
  · intro i j h
    have h₁ := Equiv.sum_comp (Equiv.addRight i) (fun t => a t*a (t+(j-i)))
    have h₂ := (Equiv.subLeft i).sum_comp (fun t => b t*b (t+(j-i)))
    have he (t : G) : t+i+(j-i)=t+j := by abel
    have hf (t : G) : i-t+(j-i)=j-t := by abel
    change (∑ t, a (t+i)*a (t+i+(j-i)))=∑ t, a t*a (t+(j-i)) at h₁
    simp only [he] at h₁
    simp only [Equiv.subLeft_apply,hf] at h₂
    rw [h₁,h₂]
    exact hc _ (fun e => h (sub_eq_zero.mp e).symm)

/-- The integer input tests every nonzero cyclic shift of two sign words. -/
def HasPair (r : ℕ) : Prop := ∃ a b : ℕ, ∀ s : Fin (2*r), s.val ≠ 0 →
  autocorr (2*r) a s + autocorr (2*r) b s = 0

theorem multiplier {m r : ℕ} (hm : Odd m) (hr : Odd r) (pair : HasPair r)
    (n : ℕ) (hn : Even n) (H : HasMH m n) : HasMH m ((r*(m+2))*n) := by
  obtain ⟨a,b,hab⟩ := pair
  let : NeZero r := ⟨by obtain ⟨k,h⟩ := hr; omega⟩
  obtain ⟨f,g,hf,hg,comp⟩ := HadamardGolayPrimePowers.cyclic_pair (m:=m) hr hab
  obtain ⟨f',g',hf',hg',comp'⟩ := HadamardOddInflation.expand_pair
    (by simp : ((m+2:ℕ):ZMod m)=2) f g hf hg comp
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    HadamardPhaseMultiplication.pair_multiplier hm hn H (phasePair hf' hg' comp')

#print axioms multiplier
end HadamardGolayMixedMultiplier
