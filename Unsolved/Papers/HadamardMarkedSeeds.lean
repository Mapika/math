import Unsolved.Papers.HadamardMinorExtension
import Unsolved.Papers.HadamardProgressionSeeds

/-!
# Modular Hadamard seeds in every progression containing a prescribed sign matrix

The sign encoding on unit-coordinate rows is the Walsh embedding in
Banica, Nechita and Schlenker, Proposition 2.2 (arXiv:1311.0764).
Here the alphabet size is an odd prime in the class four modulo the
odd modulus. A tensor power preserves the quarter-order progression.
-/
namespace HadamardMarkedSeeds
open HadamardModular HadamardMinorExtension
open scoped BigOperators

private def letter {t : ℕ} (i j : Fin t) : ℤ := if i=j then -1 else 1

private theorem letter_dot {t : ℕ} (i j : Fin t) (hne : i≠j) :
    (∑ z, letter i z * letter j z)=(t:ℤ)-4 := by
  have each (z : Fin t) : letter i z*letter j z=1-(if z=i then 2 else 0)-(if z=j then 2 else 0) := by
    by_cases a : z=i <;> by_cases b : z=j <;>
      first | exact (hne (a.symm.trans b)).elim | norm_num [letter,show (i=z) ↔ (z=i) from eq_comm,show (j=z) ↔ (z=j) from eq_comm,a,b,hne,hne.symm]
  simp_rw [each,Finset.sum_sub_distrib]
  simp
  ring

private def word {t L : ℕ} (i j : Fin L → Fin t) : ℤ := ∏ z, letter (i z) (j z)

private theorem word_sign {t L : ℕ} (i j : Fin L → Fin t) : word i j=1 ∨ word i j= -1 := by
  have each (z : Fin L) : letter (i z) (j z)*letter (i z) (j z)=1 := by
    by_cases h : i z=j z <;> simp [letter,h]
  have sq : word i j * word i j=1 := by simp only [word,← Finset.prod_mul_distrib,each,Finset.prod_const_one]
  have zero : (word i j-1)*(word i j+1)=0 := by linear_combination sq
  rcases mul_eq_zero.mp zero with h|h <;> omega

private theorem word_orthogonal {m t L : ℕ} (ht : (t:ZMod m)=4)
    (i j : Fin L → Fin t) (neq : i≠j) : (m:ℤ)∣∑ z, word i z * word j z := by
  classical
  obtain ⟨d,hd⟩ : ∃ x, i x≠j x := by by_contra! h; exact neq (funext h)
  have product : (∑ z,word i z*word j z) = ∏ x, ∑ y,letter (i x) y*letter (j x) y := by
    simp only [word,← Finset.prod_mul_distrib,Fintype.prod_sum]
  rw [product]
  apply dvd_trans _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ d))
  rw [letter_dot _ _ hd]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  push_cast
  rw [ht,sub_self]

private theorem tensor_words {d m t L n : ℕ} (ht : (t:ZMod m)=4)
    (H : Matrix (Fin (d*n)) (Fin (d*n)) (ZMod (d*m))) (ok : IsMH H) :
    IsMH (fun i j : Fin (d*n) × (Fin L → Fin t) => H i.1 j.1*(word i.2 j.2:ZMod (d*m))) := by
  refine ⟨?_,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩
    rcases ok.sign i j with a|a <;> rcases word_sign x y with b|b <;> simp [a,b]
  · rintro ⟨i,x⟩ ⟨j,y⟩ hne
    let M := d*m
    change (∑ z : Fin (d*n) × (Fin L → Fin t), (H i z.1*(word x z.2:ZMod M))*(H j z.1*(word y z.2:ZMod M)))=0
    have term (a : Fin (d*n)) (z : Fin L → Fin t) : (H i a*(word x z:ZMod M))*(H j a*(word y z:ZMod M)) =
        (H i a*H j a)*((word x z*word y z:ℤ):ZMod M) := by push_cast; ring
    rw [Fintype.sum_prod_type]
    simp only [term,← Finset.mul_sum,← Finset.sum_mul,← Int.cast_sum]
    by_cases eq : i=j
    · subst j
      have hxy : x≠y := fun h => hne (Prod.ext rfl h)
      have diag := ok.gram i i
      rw [if_pos rfl,Fintype.card_fin] at diag
      change (∑ a,H i a*H i a)=(d*n:ℕ) at diag
      rw [diag]
      obtain ⟨b,hb⟩ := word_orthogonal ht x y hxy
      rw [hb]
      have zero : (((d*n:ℕ):ZMod M))*((m:ℤ)*b:ℤ)=0 := by
        push_cast
        calc
          _ = (↑(d*m:ℕ):ZMod M)*((n:ZMod M)*b) := by push_cast; ring
          _ = 0 := by change (M:ZMod M)*_=0; simp
      exact zero
    · rw [ok.orthogonal i j eq,zero_mul]

private theorem encode {s t L : ℕ} (hs : s<L) (ht : s+2<t)
    (C : Matrix (Fin s) (Fin s) ℤ) (sign : ∀ i j, C i j=1 ∨ C i j= -1) :
    ∃ row col : Fin s ↪ (Fin L → Fin t), ∀ i j, word (row i) (col j)=C i j := by
  classical
  let row (i : Fin s) (z : Fin L) : Fin t := ⟨if z.val=i.val then 0 else 1,by split <;> omega⟩
  let tag (j : Fin s) : Fin t := ⟨j.val+2,by omega⟩
  let col (j : Fin s) (z : Fin L) : Fin t := if h : z.val<s then
      if C ⟨z.val,h⟩ j= -1 then ⟨0,by omega⟩ else tag j
    else tag j
  have rows : Function.Injective row := by
    intro i j e
    have h := congrArg Fin.val (congrFun e ⟨i.val,by omega⟩)
    by_contra ne
    have ne' : i.val≠j.val := fun hh => ne (Fin.ext hh)
    simp [row,ne'] at h
  have cols : Function.Injective col := by
    intro i j e
    have h := congrArg Fin.val (congrFun e ⟨s,hs⟩)
    exact Fin.ext (by simpa [col,tag] using h)
  refine ⟨⟨row,rows⟩,⟨col,cols⟩,?_⟩
  intro i j
  let pos : Fin L := ⟨i.val,by omega⟩
  change (∏ z,letter (row i z) (col j z))=C i j
  rw [Finset.prod_eq_single pos]
  · rcases sign i j with h|h
    · simp [letter,row,col,pos,Fin.ext_iff,tag,i.isLt,h]
    · simp [letter,row,col,pos,i.isLt,h]
  · intro z _ hz
    have idx : z.val≠i.val := fun h => hz (Fin.ext h)
    by_cases b : z.val<s
    · by_cases c : C ⟨z.val,b⟩ j= -1 <;> simp [letter,row,col,idx,b,c,tag,Fin.ext_iff]
    · simp [letter,row,col,idx,b,tag,Fin.ext_iff]
  · simp

private theorem pointed {m n : ℕ} (hn : 0<n) (H : HasMH m n) :
    ∃ A : Matrix (Fin n) (Fin n) (ZMod m), IsMH A ∧ ∃ a : Fin n, A a a=1 := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨A,hA,first,_⟩ := normalized H
    exact ⟨A,hA,0,first 0⟩

private theorem reindex {m s : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix ι ι (ZMod m)) (ok : IsMH A) (row col : Fin s ↪ ι)
    (C : Matrix (Fin s) (Fin s) ℤ) (eq : ∀ i j,A (row i) (col j)=(C i j:ZMod m)) :
    Marked m (Fintype.card ι) C := by
  classical
  let f := Fintype.equivFin ι
  refine ⟨fun i j => A (f.symm i) (f.symm j),⟨fun i j => ok.sign _ _,?_⟩,
    row.trans f.toEmbedding,col.trans f.toEmbedding,?_⟩
  · intro i j h
    exact (f.symm.sum_comp (fun z => A (f.symm i) z * A (f.symm j) z)).trans
      (ok.orthogonal _ _ (fun e => h (f.symm.injective e)))
  · simpa using eq

/-- Mark a given positive order by tensoring with a power of a sign
matrix. The reduced order stays in the same class modulo D. -/
theorem mark_scaled {d m D s k : ℕ} (hm : Odd m) (hD : 0<D) (hk : 0<d*k)
    (C : Matrix (Fin s) (Fin s) ℤ) (hsign : ∀ i j,C i j=1 ∨ C i j= -1)
    (H : HasMH (d*m) (d*k)) :
    ∃ u : ℕ, k≤u ∧ u≡k [MOD D] ∧ Marked (d*m) (d*u) C := by
  classical
  have hmpos : 0<m := by obtain ⟨j,hj⟩ := hm; omega
  let : NeZero m := ⟨hmpos.ne'⟩
  have hfour : IsUnit (4:ZMod m) := (ZMod.isUnit_iff_coprime 4 m).mpr
    ((Nat.coprime_two_left.mpr hm).pow_left 2)
  obtain ⟨t,ht,hp,hr⟩ := Nat.forall_exists_prime_gt_and_eq_mod hfour (D+s+2)
  have cop : t.Coprime D := hp.coprime_iff_not_dvd.mpr (fun h => absurd (Nat.le_of_dvd hD h) (by omega))
  let L := D.totient*(s+1)
  have pow1 : t^L ≡ 1 [MOD D] := by
    dsimp [L]; rw [pow_mul]; simpa using (Nat.ModEq.pow_totient cop).pow (s+1)
  have hL : s<L := by
    dsimp [L]; have := Nat.totient_pos.mpr hD; nlinarith
  obtain ⟨A,hA,a,ha⟩ := pointed hk H
  obtain ⟨row,col,eq⟩ := encode hL (by omega : s+2<t) C hsign
  let f := fun i j : Fin (d*k) × (Fin L → Fin t) => A i.1 j.1*(word i.2 j.2:ZMod (d*m))
  let embed (e : Fin s ↪ (Fin L → Fin t)) : Fin s ↪ Fin (d*k) × (Fin L → Fin t) :=
    ⟨fun i => (a,e i),fun i j he => e.injective (congrArg Prod.snd he)⟩
  have lab (i j) : f (embed row i) (embed col j)=(C i j : ZMod (d*m)) := by
    change A a a * (word (row i) (col j):ZMod (d*m))=_
    rw [ha,one_mul,eq]
  have result := reindex f (tensor_words hr A hA) (embed row) (embed col) C lab
  refine ⟨k*t^L,Nat.le_mul_of_pos_right k (pow_pos hp.pos _),?_,?_⟩
  · simpa using (Nat.ModEq.refl k).mul pow1
  · simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Nat.mul_assoc] using result

/-- Every progression of quarter-orders contains arbitrarily large matrices
with any prescribed square sign block, including repeated columns or rows. -/
theorem arbitrarily_large {m D s : ℕ} (hm : Odd m) (hD : 0<D)
    (C : Matrix (Fin s) (Fin s) ℤ) (hsign : ∀ i j,C i j=1 ∨ C i j= -1) (r bound : ℕ) :
    ∃ k : ℕ, bound<k ∧ k≡r [MOD D] ∧ Marked (4*m) (4*k) C := by
  obtain ⟨k,hk,hkr,H⟩ := HadamardProgressionSeeds.arbitrarily_large hm hD r bound
  obtain ⟨u,hu,hur,marked⟩ := mark_scaled hm hD (by omega : 0<4*k) C hsign H
  exact ⟨u,lt_of_lt_of_le hk hu,hur.trans hkr,marked⟩

#print axioms mark_scaled
#print axioms arbitrarily_large
end HadamardMarkedSeeds
