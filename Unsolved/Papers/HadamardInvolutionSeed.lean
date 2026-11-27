import Unsolved.Papers.HadamardOddCompositeSquares
import Unsolved.Papers.HadamardProgressionSeeds

/-!
# Twice-odd orders from projective designs at an odd composite modulus

An involution in the residue ring selects a projective field size. In
dimension twice the modulus, the classical point–hyperplane design has
row sum zero and common intersection minus the chosen involution.
Kuperberg's signed incidence extension changes the order by two modulo
four while preserving the desired residue modulo the odd modulus.
-/

namespace HadamardInvolutionSeed
open HadamardModular HadamardProjectiveDesign
open scoped BigOperators HadamardProjectiveDesign

private theorem paired_sum {R : Type*} [CommRing R] (c : R) (hc : c^2=1) (j : ℕ) :
    ∑ i ∈ Finset.range (2*j), c^i = (j:R)*(1+c) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,pow_succ,pow_mul,hc,one_pow]
    push_cast
    ring

/-- For every local choice of signs, an actual order two modulo four
realizes four times the chosen involution. -/
theorem seed {m : ℕ} (hm : Odd m) (c : ZMod m) (hc : c^2=1) :
    ∃ n : ℕ, n%4=2 ∧ (n:ZMod m)=4*c ∧ HasMH m n := by
  classical
  have mpos : 0<m := by obtain ⟨i,hi⟩ := hm; omega
  let : NeZero m := ⟨mpos.ne'⟩
  let u : (ZMod m)ˣ := ⟨c,c,by simpa only [pow_two] using hc,by simpa only [pow_two] using hc⟩
  obtain ⟨t,_,ht,ht4,htc⟩ := HadamardOddUnitPropagation.prime_mod_four hm u
    (by decide : Nat.Coprime 1 4) 2
  change (t:ZMod m)=c at htc
  let : Fact t.Prime := ⟨ht⟩
  let d := 2*m
  let v := pointsOfRank t (d+1)
  have dpos : 0<d := by dsimp [d]; omega
  have powd : c^d=1 := by simp [d,pow_mul,hc]
  have prev : c^(d-1)=c := by
    calc
      c^(d-1) = c^(d-1)*c^2 := by rw [hc,mul_one]
      _ = c^d*c := by rw [pow_two,← mul_assoc,← pow_succ,Nat.sub_add_cancel dpos]
      _ = c := by rw [powd,one_mul]
  have sums (a : ℕ) : (pointsOfRank t a : ZMod m) = ∑ i ∈ Finset.range a, c^i := by
    simp [pointsOfRank,htc]
  have row0 : (pointsOfRank t d : ZMod m)=0 := by rw [sums,paired_sum c hc m,ZMod.natCast_self,zero_mul]
  have sum0 := (sums d).symm.trans row0
  have pairval : (pointsOfRank t (d-1) : ZMod m)= -c := by
    have h := Finset.sum_range_succ (fun i => c^i) (d-1)
    rw [Nat.sub_add_cancel dpos,sum0,prev] at h
    rw [sums]
    linear_combination -h
  have hv : (v:ZMod m)=1 := by
    change (pointsOfRank t (d+1):ZMod m)=1
    rw [sums,Finset.sum_range_succ,sum0,powd,zero_add]
  have t4 : (t:ZMod 4)=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff t 1 4).mpr ht4
  have v4 : v%4=3 := by
    have eq : (v:ZMod 4)=(d+1:ℕ) := by simp [v,pointsOfRank,t4]
    have h := (ZMod.natCast_eq_natCast_iff v (d+1) 4).mp eq
    change v%4=(d+1)%4 at h
    obtain ⟨z,hz⟩ := hm
    dsimp [d] at h
    omega
  obtain ⟨a,apos,ha,HA⟩ := HadamardProgressionSeeds.arbitrarily_large hm mpos c.val 0
  have ha' : (a:ZMod m)=c := (ZMod.natCast_eq_natCast_iff ..).mpr ha |>.trans (ZMod.natCast_zmod_val c)
  let b := 4*a-1
  have b1 : b+1=4*a := by dsimp [b]; omega
  have br : (b:ZMod m)+1=4*c := by exact_mod_cast (show ((b+1:ℕ):ZMod m)=4*c by rw [b1]; push_cast; rw [ha'])
  obtain ⟨A,hs,hG⟩ := (hasMH_iff_integer ..).mp HA
  have H : HasMH m (b+1) := by
    rw [b1]
    exact (hasMH_iff_integer ..).mpr ⟨A,hs,fun i j => (hG i j).of_dvd
      (by exact_mod_cast (dvd_mul_left m 4))⟩
  let F := ZMod t
  let D := incidence F d (ZMod m)
  let S (i j : Points F d) := 1-2*D i j
  have card : Fintype.card (Points F d) = v := by simp [F,v,point_count]
  obtain ⟨hbin,hr,_,hp⟩ := incidence_counts (F:=F) (d:=d) (ZMod m)
  have row i : ∑ j, D i j=0 := by simpa only [D,F,ZMod.card,row0] using hr i
  have pair i j (hij : i≠j) : ∑ z, D i z*D j z= -c := by
    simpa only [D,F,ZMod.card,pairval] using hp i j hij
  have grow : HasMH m (b+v) := by
    rw [← card]
    apply extend_sign H S _ _ _ (card ▸ hv)
    · intro i j
      rcases hbin i j with h|h
      · left; change D i j=0 at h; simp [S,h]
      · right; change D i j=1 at h; simp only [S,h,mul_one]; ring
    · intro i
      simp only [S,Finset.sum_sub_distrib,← Finset.mul_sum,row,mul_zero,sub_zero,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,card,hv]
    · intro i j hij
      have entry (z) : S i z*S j z=4*(D i z*D j z)-2*D i z-2*D j z+1 := by dsimp [S]; ring
      simp only [entry,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,row,
        pair i j hij,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,card,hv,mul_zero,sub_zero]
      linear_combination br
  exact ⟨b+v,by omega,by push_cast; rw [hv,br],grow⟩

#print axioms seed
end HadamardInvolutionSeed
