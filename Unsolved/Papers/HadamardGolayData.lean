import Unsolved.Papers.HadamardMaskCheck

/-!
# Five published periodic Golay pairs

A mask bit at index i is one precisely at the negative entries of the
source word, indexed from zero. All nonzero cyclic displacements are
verified over the integers, so the witnesses apply at every modulus.

For lengths 26 and 58 use the first pair in Lumsden, Kotsireas and
Bright's files 26-unique-pairs-found and 58-unique-pairs-found:
https://doi.org/10.5281/zenodo.12792345 .
For lengths 74, 122 and 202 use Đoković and Kotsireas, sections 3.1
(first pair), 3.3 and 3.5: https://arxiv.org/abs/1310.5773 .
Each mask is the union of the multiplicative H-orbits of the listed
representatives of X or Y, reduced modulo the indicated period.
-/

namespace HadamardGolayData
open HadamardMaskCheck

/-- The two masks have complementary integer periodic autocorrelations. -/
theorem known (p : ℕ) (hp : p ∈ [13,29,37,61,101]) :
    ∃ a b : ℕ, ∀ s : Fin (2*p), s.val ≠ 0 →
      autocorr (2*p) a s + autocorr (2*p) b s = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0x24453f, 0x18d22b, by decide +kernel⟩
  · exact ⟨0x314941e23447ff, 0x14b464532826687, by decide +kernel⟩
  · exact ⟨0x1c0d56efd06f0c113d2, 0x122b8f2c12842731356, by decide +kernel⟩
  · exact ⟨0x3aa81c5952e77093b708a421ae1a74a, 0x32647f2699daa0792dfc2100b08e0d8, by decide +kernel⟩
  · exact ⟨0x1cacda7e1bd1b7588651684f18562041f5927aec74c57f4ba14, 0x3060236304a0ef70374545dccb0becd122f0a53828c1233dbda, by decide +kernel⟩

/-- Additional integer pairs for the product construction. Periods ten
and 34 use the first published representatives of Dumičić Danilović et al.
(ten) and the Zenodo dataset above (34). Periods 82 and 226 are the first
examples of §§3.2 and 3.6 in Đoković–Kotsireas. -/
theorem product_inputs (p : ℕ) (hp : p ∈ [5,17,41,113]) :
    ∃ a b : ℕ, ∀ s : Fin (2*p), s.val ≠ 0 →
      autocorr (2*p) a s + autocorr (2*p) b s = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact ⟨0x143, 0x83, by decide +kernel⟩
  · exact ⟨0x142714ff, 0x4944c68b, by decide +kernel⟩
  · exact ⟨0x29c7a8bf9b07ddbda9806, 0x2511d0b98a76493cf1412, by decide +kernel⟩
  · exact ⟨0x49ac6f729d51b3af31cab81a9b4fa7292807665502628b70d809867a, 0x1b149c087fa0476d041c355f5ee58c248b413c346262ddd2e2fe8f120, by decide +kernel⟩

#print axioms product_inputs
#print axioms known
end HadamardGolayData
