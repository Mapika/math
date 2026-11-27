import Unsolved.Papers.HadamardGoethalsSeidel

/-!
# The Seberry–Yamada product of T-matrices and a developed Hadamard matrix

Seberry and Yamada, *On the products of Hadamard matrices, Williamson matrices
and other orthogonal matrices using M-structures*, Theorem 4, JCMCC 7 (1990),
https://combinatorialpress.com/article/jcmcc/Volume%2007/vol-007-paper%206.pdf .
We formalize the Hadamard specialization on two finite additive abelian groups.
Each position of the T-words selects a signed block row of the second input.
The Gram identity of that input reduces the four output autocorrelations to
those of the T-words. The Goethals–Seidel construction completes the proof.
-/

namespace HadamardAbelianProduct
open HadamardModular HadamardGoethalsSeidel

variable {U G : Type*} [AddCommGroup U] [Fintype U] [AddCommGroup G] [Fintype G]

/-- At each group element precisely one word has a sign, and the others vanish. -/
def DisjointSigns {α : Type*} (T : Fin 4 → α → ℤ) : Prop :=
  ∀ x, ∃ i, (T i x = 1 ∨ T i x = -1) ∧ ∀ k, k ≠ i → T k x = 0

/-- Develop each of the sixteen words by differences in the same group. -/
def develop (h : Fin 4 → Fin 4 → G → ℤ) : Matrix (Fin 4 × G) (Fin 4 × G) ℤ :=
  fun i j => h i.1 j.1 (j.2-i.2)

/-- The four product words, one for each block column. -/
def productWords (T : Fin 4 → U → ℤ) (h : Fin 4 → Fin 4 → G → ℤ)
    (j : Fin 4) (x : U × G) : ℤ := ∑ i, T i x.1 * h i j x.2

private theorem select {α : Type*} (T : Fin 4 → α → ℤ) (x : α) (i : Fin 4)
    (zero : ∀ k, k ≠ i → T k x = 0) (v : Fin 4 → ℤ) :
    ∑ k, T k x * v k = T i x * v i := by
  apply Finset.sum_eq_single i
  · intro k _ hki; simp [zero k hki]
  · simp

/-- Four T-words on `U` multiply a four-by-four matrix of developed blocks
on `G`. Only the orthogonality of the full second matrix is required. -/
theorem construct (T : Fin 4 → U → ℤ) (hT : DisjointSigns T)
    (complementary : ∀ s : U, s ≠ 0 → ∑ i, corr (m:=0) (T i) (T i) s = 0)
    (h : Fin 4 → Fin 4 → G → ℤ) (H : IsMH (m:=0) (develop h)) :
    HasMH 0 (4 * Fintype.card U * Fintype.card G) := by
  classical
  let f := productWords T h
  have sign (j : Fin 4) : IsSign (m:=0) (f j) := by
    rintro ⟨x,g⟩
    obtain ⟨i,hi,hz⟩ := hT x
    change (∑ k, T k x * h k j g) = 1 ∨ (∑ k, T k x * h k j g) = -1
    rw [select T x i hz]
    have hs : h i j g = 1 ∨ h i j g = -1 := by
      have hs := H.sign (i,0) (j,g)
      change h i j (g-0) = (1 : ℤ) ∨ h i j (g-0) = -(1 : ℤ) at hs
      simpa using hs
    rcases hi with hi|hi <;> rcases hs with hs|hs <;> simp [hi,hs]
  have localGram (x s : U) (t : G) :
      ∑ j, ∑ g, f j (x,g)*f j (x+s,g+t) =
        (if t=0 then (4 * Fintype.card G : ℤ) else 0) *
          ∑ i, T i x*T i (x+s) := by
    obtain ⟨i,_,hx⟩ := hT x
    obtain ⟨k,_,hy⟩ := hT (x+s)
    have row (j : Fin 4) (g : G) : f j (x,g) * f j (x+s,g+t) =
        (T i x*T k (x+s)) * (h i j g*h k j (g+t)) := by
      change (∑ a, T a x*h a j g) * (∑ a, T a (x+s)*h a j (g+t)) = _
      rw [select T x i hx,select T (x+s) k hy]; ring
    have hg := H.gram (i,0) (k,-t)
    rw [Fintype.sum_prod_type] at hg
    change (∑ j, ∑ g, h i j (g-0)*h k j (g- -t)) =
      (if (i,(0:G))=(k,-t) then (Fintype.card (Fin 4 × G) : ℤ) else 0) at hg
    simp only [sub_zero,sub_neg_eq_add,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_ofNat] at hg
    simp_rw [row,← Finset.mul_sum]
    rw [hg,select T x i hx]
    by_cases same : i=k
    · subst k
      by_cases ht : t=0 <;> simp [ht,mul_comm,Prod.mk.injEq]
    · simp [same,hy i same]
  have vanish (p : U × G) (hp : p≠0) : ∑ j, corr (m:=0) (f j) (f j) p = 0 := by
    obtain ⟨s,t⟩ := p
    change (∑ j, ∑ z : U×G, f j z * f j (z+(s,t))) = (0:ℤ)
    simp only [Fintype.sum_prod_type,Prod.mk_add_mk]
    rw [Finset.sum_comm]
    simp_rw [localGram,← Finset.mul_sum]
    by_cases ht : t=0
    · have hs : s≠0 := fun e => hp (Prod.ext e ht)
      have hc := complementary s hs
      change (∑ i, ∑ x, T i x*T i (x+s)) = (0:ℤ) at hc
      rw [Finset.sum_comm] at hc
      rw [hc,mul_zero]
    · simp [ht]
  have result := HadamardGoethalsSeidel.construct (sign 0) (sign 1) (sign 2) (sign 3)
    (fun p hp => by simpa only [Fin.sum_univ_four] using vanish p hp)
  simpa only [Fintype.card_prod,Nat.mul_assoc] using result

#print axioms construct

end HadamardAbelianProduct
