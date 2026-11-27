import Unsolved.Papers.HadamardGoethalsSeidel

/-!
# From the even-incidence supplementary difference sets of Xia et al. to T-matrices

The four-by-four Walsh transform of the four sign indicators, divided by four,
has one signed nonzero coordinate at each group element. The difference-set
counts supply complementary autocorrelations. Theorem 6 of Xia, Xia, Seberry
and Zuo supplies the group and sets at the prime-square orders in Theorem 7.
-/

namespace HadamardXiaTMatrix
open scoped BigOperators

private def sign (b : Bool) : ℤ := if b then -1 else 1

private def walsh (bits : Fin 4 → Bool) (i : Fin 4) : ℤ :=
  let a := sign (bits 0)
  let b := sign (bits 1)
  let c := sign (bits 2)
  let d := sign (bits 3)
  ![(a+b+c+d)/4,(a+b-c-d)/4,(a-b+c-d)/4,(a-b-c+d)/4] i

private theorem one_sign : ∀ bits : Fin 4 → Bool,
    Even (Finset.univ.filter (fun i => bits i)).card →
    ∃ i, (walsh bits i=1 ∨ walsh bits i= -1) ∧ ∀ j, j≠i → walsh bits j=0 := by
  decide +kernel

private theorem gram : ∀ bits bits' : Fin 4 → Bool,
    Even (Finset.univ.filter (fun i => bits i)).card →
    Even (Finset.univ.filter (fun i => bits' i)).card →
    4*(∑ i, walsh bits i*walsh bits' i) = ∑ i, sign (bits i)*sign (bits' i) := by
  decide +kernel

/-- Even incidence and the joint difference counts produce a group-indexed T-system. -/
theorem of_sds {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Fin 4 → Finset G) (k l : ℕ) (hk : ∀ i, (D i).card=k)
    (he : ∀ x : G, Even ((Finset.univ : Finset (Fin 4)).filter (fun i => x∈D i)).card)
    (hd : ∀ s : G, s≠0 →
      ∑ i, (Finset.univ.filter (fun x => x∈D i ∧ x+s∈D i)).card=l)
    (bal : Fintype.card G + l = 4*k) :
    ∃ t : Fin 4 → G → ℤ,
      (∀ x, ∃ i, (t i x=1 ∨ t i x= -1) ∧ ∀ j, j≠i → t j x=0) ∧
      ∀ s : G, s≠0 → ∑ i, HadamardGoethalsSeidel.corr (m:=0) (t i) (t i) s=0 := by
  classical
  let bits (x : G) (i : Fin 4) : Bool := decide (x∈D i)
  have hbits (x : G) : Even ((Finset.univ : Finset (Fin 4)).filter (fun i => bits x i)).card := by
    simpa [bits] using he x
  refine ⟨fun i x => walsh (bits x) i,fun x => one_sign _ (hbits x),?_⟩
  intro s hs
  change (∑ i, ∑ x, walsh (bits x) i*walsh (bits (x+s)) i) = 0
  let b (i : Fin 4) (x : G) : ℤ := if x∈D i then 1 else 0
  have sum_b (i) : ∑ x, b i x = (k:ℤ) := by
    simp [b,hk]
  have sum_bs (i) : ∑ x, b i (x+s)=(k:ℤ) :=
    (Equiv.sum_comp (Equiv.addRight s) (b i)).trans (sum_b i)
  have sum_bb : ∑ i, ∑ x, b i x*b i (x+s) = (l:ℤ) := by
    have bij (i : Fin 4) (x : G) : b i x*b i (x+s) = if x∈D i ∧ x+s∈D i then 1 else 0 := by
      by_cases h : x∈D i <;> simp [b,h]
    simp_rw [bij]
    exact_mod_cast (by simpa using hd s hs)
  have row (i : Fin 4) :
      ∑ x, sign (bits x i)*sign (bits (x+s) i) =
        Fintype.card G-4*(k:ℤ) + 4*∑ x, b i x*b i (x+s) := by
    have ind (x : G) : sign (bits x i) = 1-2*b i x := by
      by_cases h : x∈D i <;> simp [bits,sign,b,h]
    have mul (x : G) : sign (bits x i)*sign (bits (x+s) i) =
        1-2*b i x-2*b i (x+s)+4*(b i x*b i (x+s)) := by rw [ind,ind]; ring
    simp_rw [mul]
    simp [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,sum_b,sum_bs]
    ring
  have per := fun x : G => gram _ _ (hbits x) (hbits (x+s))
  have sums : 4*(∑ i, ∑ x, walsh (bits x) i*walsh (bits (x+s)) i) =
      4*(Fintype.card G-4*(k:ℤ)) + 4*l := by
    calc
      _ = ∑ x, 4*(∑ i, walsh (bits x) i*walsh (bits (x+s)) i) := by rw [Finset.sum_comm,Finset.mul_sum]
      _ = ∑ x, ∑ i, sign (bits x i)*sign (bits (x+s) i) := Finset.sum_congr rfl fun x _ => per x
      _ = ∑ i, ∑ x, sign (bits x i)*sign (bits (x+s) i) := Finset.sum_comm
      _ = _ := by simp_rw [row]; simp [Finset.sum_add_distrib,← Finset.mul_sum,sum_bb]; ring
  have hb : (Fintype.card G:ℤ) + l = 4*k := by exact_mod_cast bal
  linarith

/-- Numerical specialization to the published finite-field parameters. -/
theorem of_xia_counts {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {q : ℕ} (hq : q%8=3) (card : Fintype.card G=q^2)
    (D : Fin 4 → Finset G) (hk : ∀ i, (D i).card=q*((q-1)/2))
    (he : ∀ x : G, Even ((Finset.univ : Finset (Fin 4)).filter (fun i => x∈D i)).card)
    (hd : ∀ s : G, s≠0 →
      ∑ i, (Finset.univ.filter (fun x => x∈D i ∧ x+s∈D i)).card=q*(q-2)) :
    ∃ t : Fin 4 → G → ℤ,
      (∀ x, ∃ i, (t i x=1 ∨ t i x= -1) ∧ ∀ j, j≠i → t j x=0) ∧
      ∀ s : G, s≠0 → ∑ i, HadamardGoethalsSeidel.corr (m:=0) (t i) (t i) s=0 := by
  apply of_sds D _ _ hk he hd
  rw [card, pow_two, ← Nat.mul_add, show 4*(q*((q-1)/2)) = q*(4*((q-1)/2)) by ring]
  congr 1
  omega

#print axioms of_xia_counts
#print axioms of_sds
end HadamardXiaTMatrix
