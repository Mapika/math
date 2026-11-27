import Unsolved.Papers.HadamardPeriodicComposition
import Unsolved.Papers.HadamardMod128Order404
import Unsolved.Papers.HadamardMod128Census

/-!
# Thirty-eight more modulus-128 inputs

One four-row border was found by a modular multiplier search. The other
orders have published ordinary constructions. The finite component words
for the periodic product are extracted from SageMath's Cooper–Wallis and
Williamson tables. The four cyclic difference families come from its
supplementary-difference-set tables. Source tables:
https://github.com/sagemath/sage/blob/7de6949a420f3cbcdd91a1ca6c9b44c7a63d51db/src/sage/combinat/t_sequences.py
https://github.com/sagemath/sage/blob/58cd141c697bebba9075eba6052403d67e742721/src/sage/combinat/matrices/hadamard_matrix.py
https://github.com/sagemath/sage/blob/cd5739da71d8f5bc5e82aef487d7c96cc060bd24/src/sage/combinat/designs/difference_family.py
-/

namespace HadamardMod128CensusExtra
open HadamardPeriodicComposition HadamardGoethalsSeidel HadamardModular
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem T3 : ∀ s : Fin 3, s ≠ 0 →
    (∑ i, if tagAt 0x24 i = tagAt 0x24 (i+s) then
      maskWord 0x2 i * maskWord 0x2 (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T5 : ∀ s : Fin 5, s ≠ 0 →
    (∑ i, if tagAt 0x290 i = tagAt 0x290 (i+s) then
      maskWord 0x2 i * maskWord 0x2 (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T9 : ∀ s : Fin 9, s ≠ 0 →
    (∑ i, if tagAt 0x2f910 i = tagAt 0x2f910 (i+s) then
      maskWord 0x184 i * maskWord 0x184 (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T11 : ∀ s : Fin 11, s ≠ 0 →
    (∑ i, if tagAt 0x2e9500 i = tagAt 0x2e9500 (i+s) then
      maskWord 0x2c i * maskWord 0x2c (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T13 : ∀ s : Fin 13, s ≠ 0 →
    (∑ i, if tagAt 0x2aa9110 i = tagAt 0x2aa9110 (i+s) then
      maskWord 0x1a08 i * maskWord 0x1a08 (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T15 : ∀ s : Fin 15, s ≠ 0 →
    (∑ i, if tagAt 0x2ffe4410 i = tagAt 0x2ffe4410 (i+s) then
      maskWord 0x8d4 i * maskWord 0x8d4 (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T19 : ∀ s : Fin 19, s ≠ 0 →
    (∑ i, if tagAt 0x2eeee55554 i = tagAt 0x2eeee55554 (i+s) then
      maskWord 0x62160 i * maskWord 0x62160 (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T23 : ∀ s : Fin 23, s ≠ 0 →
    (∑ i, if tagAt 0x2bbb95550000 i = tagAt 0x2bbb95550000 (i+s) then
      maskWord 0x2a4886 i * maskWord 0x2a4886 (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T25 : ∀ s : Fin 25, s ≠ 0 →
    (∑ i, if tagAt 0x2abaea9040040 i = tagAt 0x2abaea9040040 (i+s) then
      maskWord 0x1d90150 i * maskWord 0x1d90150 (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T27 : ∀ s : Fin 27, s ≠ 0 →
    (∑ i, if tagAt 0x2eeeeee5555554 i = tagAt 0x2eeeeee5555554 (i+s) then
      maskWord 0x6dc14c0 i * maskWord 0x6dc14c0 (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T29 : ∀ s : Fin 29, s ≠ 0 →
    (∑ i, if tagAt 0x2ffaa9555500000 i = tagAt 0x2ffaa9555500000 (i+s) then
      maskWord 0x6826350 i * maskWord 0x6826350 (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T31 : ∀ s : Fin 31, s ≠ 0 →
    (∑ i, if tagAt 0x2eeeeeee55555554 i = tagAt 0x2eeeeeee55555554 (i+s) then
      maskWord 0x1f28a320 i * maskWord 0x1f28a320 (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T35 : ∀ s : Fin 35, s ≠ 0 →
    (∑ i, if tagAt 0x2fbbba955555000000 i = tagAt 0x2fbbba955555000000 (i+s) then
      maskWord 0x1d82b0c90 i * maskWord 0x1d82b0c90 (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T51 : ∀ s : Fin 51, s ≠ 0 →
    (∑ i, if tagAt 0x2eeeeeeeeeeee5555555555554 i = tagAt 0x2eeeeeeeeeeee5555555555554 (i+s) then
      maskWord 0x6b4cf01536300 i * maskWord 0x6b4cf01536300 (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T59 : ∀ s : Fin 59, s ≠ 0 →
    (∑ i, if tagAt 0x2ffbeeebaa95555555550000000000 i = tagAt 0x2ffbeeebaa95555555550000000000 (i+s) then
      maskWord 0x15630697109b3d0 i * maskWord 0x15630697109b3d0 (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T65 : ∀ s : Fin 65, s ≠ 0 →
    (∑ i, if tagAt 0x1aaaaaaaaaaaaaaaa i = tagAt 0x1aaaaaaaaaaaaaaaa (i+s) then
      maskWord 0x6ac194c0ca9fca60 i * maskWord 0x6ac194c0ca9fca60 (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T67 : ∀ s : Fin 67, s ≠ 0 →
    (∑ i, if tagAt 0x5feea75f2d5854aff0c889ea1406c68f4 i = tagAt 0x5feea75f2d5854aff0c889ea1406c68f4 (i+s) then
      maskWord 0x2edb74959f1279bc i * maskWord 0x2edb74959f1279bc (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T71 : ∀ s : Fin 71, s ≠ 0 →
    (∑ i, if tagAt 0x2ffafeeeafaa955555555555000000000000 i = tagAt 0x2ffafeeeafaa955555555555000000000000 (i+s) then
      maskWord 0x1f5b502c9460d19d60 i * maskWord 0x1f5b502c9460d19d60 (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T77 : ∀ s : Fin 77, s ≠ 0 →
    (∑ i, if tagAt 0x2ffffeafeaaaa95555555555550000000000000 i = tagAt 0x2ffffeafeaaaa95555555555550000000000000 (i+s) then
      maskWord 0x3ad3607298b023532c0 i * maskWord 0x3ad3607298b023532c0 (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T83 : ∀ s : Fin 83, s ≠ 0 →
    (∑ i, if tagAt 0x2ffaffeeeaafaa9555555555555500000000000000 i = tagAt 0x2ffaffeeeaafaa9555555555555500000000000000 (i+s) then
      maskWord 0x18385c04e59540b56ce60 i * maskWord 0x18385c04e59540b56ce60 (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private theorem T89 : ∀ s : Fin 89, s ≠ 0 →
    (∑ i, if tagAt 0x2fffbbeeeebbaaa955555555555555000000000000000 i = tagAt 0x2fffbbeeeebbaaa955555555555555000000000000000 (i+s) then
      maskWord 0x5e471206a939b0255e32c0 i * maskWord 0x5e471206a939b0255e32c0 (i+s) else (0 : ZMod 128)) = 0 := by decide +kernel

private def w1 : Fin 4 → ℕ := ![0x0, 0x0, 0x0, 0x0]
private theorem W1 : ∀ s : Fin 1, ∀ a b : Fin 4,
    (∑ k : Fin 4, ∑ j : Fin 1, qword w1 a k j * qword w1 b k (j+s)) =
      if s=0 ∧ a=b then ((4*1 : ℕ) : ZMod 128) else 0 :=
  williamson _ (by decide +kernel) (by decide +kernel)

private def w3 : Fin 4 → ℕ := ![0x0, 0x6, 0x6, 0x6]
private theorem W3 : ∀ s : Fin 3, ∀ a b : Fin 4,
    (∑ k : Fin 4, ∑ j : Fin 3, qword w3 a k j * qword w3 b k (j+s)) =
      if s=0 ∧ a=b then ((4*3 : ℕ) : ZMod 128) else 0 :=
  williamson _ (by decide +kernel) (by decide +kernel)

private def w13 : Fin 4 → ℕ := ![0x2d0, 0x1d2e, 0xedc, 0xedc]
private theorem W13 : ∀ s : Fin 13, ∀ a b : Fin 4,
    (∑ k : Fin 4, ∑ j : Fin 13, qword w13 a k j * qword w13 b k (j+s)) =
      if s=0 ∧ a=b then ((4*13 : ℕ) : ZMod 128) else 0 :=
  williamson _ (by decide +kernel) (by decide +kernel)

private def w15 : Fin 4 → ℕ := ![0x5c3a, 0x27e4, 0x2184, 0x25a4]
private theorem W15 : ∀ s : Fin 15, ∀ a b : Fin 4,
    (∑ k : Fin 4, ∑ j : Fin 15, qword w15 a k j * qword w15 b k (j+s)) =
      if s=0 ∧ a=b then ((4*15 : ℕ) : ZMod 128) else 0 :=
  williamson _ (by decide +kernel) (by decide +kernel)

private def w17 : Fin 4 → ℕ := ![0x1c78e, 0xbb74, 0x1a016, 0x12312]
private theorem W17 : ∀ s : Fin 17, ∀ a b : Fin 4,
    (∑ k : Fin 4, ∑ j : Fin 17, qword w17 a k j * qword w17 b k (j+s)) =
      if s=0 ∧ a=b then ((4*17 : ℕ) : ZMod 128) else 0 :=
  williamson _ (by decide +kernel) (by decide +kernel)

private def w19 : Fin 4 → ℕ := ![0x3168c, 0x26964, 0x5c03a, 0x3402c]
private theorem W19 : ∀ s : Fin 19, ∀ a b : Fin 4,
    (∑ k : Fin 4, ∑ j : Fin 19, qword w19 a k j * qword w19 b k (j+s)) =
      if s=0 ∧ a=b then ((4*19 : ℕ) : ZMod 128) else 0 :=
  williamson _ (by decide +kernel) (by decide +kernel)

private def w21 : Fin 4 → ℕ := ![0x187386, 0x2edd0, 0xd4cac, 0x82d04]
private theorem W21 : ∀ s : Fin 21, ∀ a b : Fin 4,
    (∑ k : Fin 4, ∑ j : Fin 21, qword w21 a k j * qword w21 b k (j+s)) =
      if s=0 ∧ a=b then ((4*21 : ℕ) : ZMod 128) else 0 :=
  williamson _ (by decide +kernel) (by decide +kernel)

private def w23 : Fin 4 → ℕ := ![0x3ba5dc, 0x498192, 0x1ca538, 0x117e88]
private theorem W23 : ∀ s : Fin 23, ∀ a b : Fin 4,
    (∑ k : Fin 4, ∑ j : Fin 23, qword w23 a k j * qword w23 b k (j+s)) =
      if s=0 ∧ a=b then ((4*23 : ℕ) : ZMod 128) else 0 :=
  williamson _ (by decide +kernel) (by decide +kernel)

private def w25 : Fin 4 → ℕ := ![0x2acd50, 0xda016c, 0x6c30d8, 0x163031a]
private theorem W25 : ∀ s : Fin 25, ∀ a b : Fin 4,
    (∑ k : Fin 4, ∑ j : Fin 25, qword w25 a k j * qword w25 b k (j+s)) =
      if s=0 ∧ a=b then ((4*25 : ℕ) : ZMod 128) else 0 :=
  williamson _ (by decide +kernel) (by decide +kernel)

private def w27 : Fin 4 → ℕ := ![0x6d198b6, 0x12e6748, 0x7050a0e, 0x7050a0e]
private theorem W27 : ∀ s : Fin 27, ∀ a b : Fin 4,
    (∑ k : Fin 4, ∑ j : Fin 27, qword w27 a k j * qword w27 b k (j+s)) =
      if s=0 ∧ a=b then ((4*27 : ℕ) : ZMod 128) else 0 :=
  williamson _ (by decide +kernel) (by decide +kernel)

private def w29 : Fin 4 → ℕ := ![0x735eb38, 0x17340b3a, 0x25c0e90, 0xda2116c]
private theorem W29 : ∀ s : Fin 29, ∀ a b : Fin 4,
    (∑ k : Fin 4, ∑ j : Fin 29, qword w29 a k j * qword w29 b k (j+s)) =
      if s=0 ∧ a=b then ((4*29 : ℕ) : ZMod 128) else 0 :=
  williamson _ (by decide +kernel) (by decide +kernel)

private def w33 : Fin 4 → ℕ := ![0xa8fc540, 0xa5e31e94, 0xc8b4b44c, 0x198279066]
private theorem W33 : ∀ s : Fin 33, ∀ a b : Fin 4,
    (∑ k : Fin 4, ∑ j : Fin 33, qword w33 a k j * qword w33 b k (j+s)) =
      if s=0 ∧ a=b then ((4*33 : ℕ) : ZMod 128) else 0 :=
  williamson _ (by decide +kernel) (by decide +kernel)

private def w37 : Fin 4 → ℕ := ![0x1aa761b956, 0x1c9a9e564e, 0x17cf3cfa0, 0x18bef3df46]
private theorem W37 : ∀ s : Fin 37, ∀ a b : Fin 4,
    (∑ k : Fin 4, ∑ j : Fin 37, qword w37 a k j * qword w37 b k (j+s)) =
      if s=0 ∧ a=b then ((4*37 : ℕ) : ZMod 128) else 0 :=
  williamson _ (by decide +kernel) (by decide +kernel)

private def w41 : Fin 4 → ℕ := ![0x34267990b0, 0x34267990b0, 0x4abe31f548, 0x1b541ce0ab6]
private theorem W41 : ∀ s : Fin 41, ∀ a b : Fin 4,
    (∑ k : Fin 4, ∑ j : Fin 41, qword w41 a k j * qword w41 b k (j+s)) =
      if s=0 ∧ a=b then ((4*41 : ℕ) : ZMod 128) else 0 :=
  williamson _ (by decide +kernel) (by decide +kernel)

private def w43 : Fin 4 → ℕ := ![0x385b3fcda1c, 0x14d42f42b28, 0x207ac935e04, 0x730a26450ce]
private theorem W43 : ∀ s : Fin 43, ∀ a b : Fin 4,
    (∑ k : Fin 4, ∑ j : Fin 43, qword w43 a k j * qword w43 b k (j+s)) =
      if s=0 ∧ a=b then ((4*43 : ℕ) : ZMod 128) else 0 :=
  williamson _ (by decide +kernel) (by decide +kernel)

private def w49 : Fin 4 → ℕ := ![0x25c8e49c4e90, 0x25c8e49c4e90, 0x1e868a314585e, 0x17975ceba7a0]
private theorem W49 : ∀ s : Fin 49, ∀ a b : Fin 4,
    (∑ k : Fin 4, ∑ j : Fin 49, qword w49 a k j * qword w49 b k (j+s)) =
      if s=0 ∧ a=b then ((4*49 : ℕ) : ZMod 128) else 0 :=
  williamson _ (by decide +kernel) (by decide +kernel)

private def w51 : Fin 4 → ℕ := ![0x7128c1983148e, 0x7128c1983148f, 0x37a2836c145ed, 0x37a2836c145ed]
private theorem W51 : ∀ s : Fin 51, ∀ a b : Fin 4,
    (∑ k : Fin 4, ∑ j : Fin 51, qword w51 a k j * qword w51 b k (j+s)) =
      if s=0 ∧ a=b then ((4*51 : ℕ) : ZMod 128) else 0 :=
  williamson _ (by decide +kernel) (by decide +kernel)

private def w57 : Fin 4 → ℕ := ![0x1cb089d02e4434e, 0x1cb089d02e4434f, 0x151b4e0841cb62b, 0x151b4e0841cb62b]
private theorem W57 : ∀ s : Fin 57, ∀ a b : Fin 4,
    (∑ k : Fin 4, ∑ j : Fin 57, qword w57 a k j * qword w57 b k (j+s)) =
      if s=0 ∧ a=b then ((4*57 : ℕ) : ZMod 128) else 0 :=
  williamson _ (by decide +kernel) (by decide +kernel)

private def w61 : Fin 4 → ℕ := ![0xd9a86fbf7d8566c, 0xd9a86fbf7d8566c, 0x1d439a5c0e9670ae, 0x2bc65a3f1698f50]
private theorem W61 : ∀ s : Fin 61, ∀ a b : Fin 4,
    (∑ k : Fin 4, ∑ j : Fin 61, qword w61 a k j * qword w61 b k (j+s)) =
      if s=0 ∧ a=b then ((4*61 : ℕ) : ZMod 128) else 0 :=
  williamson _ (by decide +kernel) (by decide +kernel)

def orders : List ℕ := [236, 324, 404, 452, 508, 964, 980, 996, 1380, 1476, 1900, 1972, 2116, 2148, 2156, 2300, 2380, 2508, 2524, 2548, 2812, 2900, 2916, 3036, 3060, 3172, 3380, 3564, 4300, 4828, 4940, 5084, 5340, 5628, 5700, 5740, 6468, 6732]

theorem certified (n : ℕ) (hn : n ∈ orders) : HasMH 128 n := by
  simp only [orders,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact of_codes (t:=59) (w:=1) 0x2ffbeeebaa95555555550000000000 0x15630697109b3d0 w1 T59 W1
  · exact of_codes (t:=3) (w:=27) 0x24 0x2 w27 T3 W27
  · exact HadamardMod128Order404.order404
  · exact HadamardMaskCheck.of_masks (n:=113)
      0xa4e1b61369dc2aaf11a4de49e36a
      0x189c302ae2efd8ee4fdd08502cfd0
      0xf60c6043d6021362886b78b9d526
      0x1ca1f0b2a809b57b0660121a6d1d4 (by decide +kernel)
  · exact HadamardMaskCheck.of_masks (n:=127)
      0x172a099c419697f17016967dc66fab16
      0x7bcbf1deab02b2e9d9de1049de49e996
      0x7feaf8c8ea95a595f8c88737c8378736
      0x6ce5f876fb953e2cabced7621af84ca0 (by decide +kernel)
  · exact HadamardMaskCheck.of_masks (n:=241)
      0x48fb25e3bb1594c7df0bfa941a96e9a25a9f5a80bc1073595c88e16c83b6
      0x19a24c3584ee7ef1a205ee6e8ecb15f3a28432113691cbfb6aa5d3c151738
      0x4605ce4dcede70da9aa3b304f1ad12fe3e8b1707af6e3981cee348e69a0
      0xad00590c0eaa442a00ace3a34df848758d23a46c03ff9b302b2f16926a58 (by decide +kernel)
  · exact of_codes (t:=5) (w:=49) 0x290 0x2 w49 T5 W49
  · exact of_codes (t:=83) (w:=3) 0x2ffaffeeeaafaa9555555555555500000000000000 0x18385c04e59540b56ce60 w3 T83 W3
  · exact of_codes (t:=15) (w:=23) 0x2ffe4410 0x8d4 w23 T15 W23
  · exact of_codes (t:=9) (w:=41) 0x2f910 0x184 w41 T9 W41
  · exact of_codes (t:=19) (w:=25) 0x2eeee55554 0x62160 w25 T19 W25
  · exact of_codes (t:=29) (w:=17) 0x2ffaa9555500000 0x6826350 w17 T29 W17
  · exact of_codes (t:=23) (w:=23) 0x2bbb95550000 0x2a4886 w23 T23 W23
  · exact HadamardMod128Census.with_border (n:=536) 7 383
      [(1, 66), (2, 66), (3, 66), (4, 66), (5, 66), (8, 66), (10, 66), (15, 66), (67, 2), (134, 2), (201, 2), (268, 1)]
      ![0x10ec, 0x8bc, 0xb52, 0xc78] ![0x0, 0x1, 0x1, 0x1] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact of_codes (t:=11) (w:=49) 0x2e9500 0x2c w49 T11 W49
  · exact of_codes (t:=23) (w:=25) 0x2bbb95550000 0x2a4886 w25 T23 W25
  · exact of_codes (t:=35) (w:=17) 0x2fbbba955555000000 0x1d82b0c90 w17 T35 W17
  · exact of_codes (t:=11) (w:=57) 0x2e9500 0x2c w57 T11 W57
  · exact HadamardMaskCheck.of_masks (n:=631)
      0x4702b04598a502176d6958826541d162f29b36d8623d1d50d2d633047b2573918bf1887cf4b7cb2c12d0c1ee702e76315b21df3394b4f54743b9e49326b0b9747d59bee5694917bf5ae65df2bf1de
      0x47942b0049988bbbf65b118c26f05d242e37b9648637d3ce3f6165784f0a2f33348d5d03fb657fb2f52a19e6a60547078538137bb55cd3f1803a9ae8f233e3c6d6cc9bee5bd5b13375bf53dd8317fe
      0x247f93244c8b415434c69680919a9f8abf68338f420385b54d6dbb1172f30d7509e80a2fcec36c74c07d0e2fa75ea5f81efb3c5278636fd474bb45d919ef0b0f0f3591e777b3055bfbca2d233fffde
      0x18702abfd30a5c2475e4959b744633754a21f47dc72dd0118617c29c87bed5d99abf38c54f1a91fb6109415ed522cf2275a27da79bcb03563f1dbf4f05a23b3345d7edd0448c59aea5adf55f7df17e (by decide +kernel)
  · exact of_codes (t:=13) (w:=49) 0x2aa9110 0x1a08 w49 T13 W49
  · exact of_codes (t:=19) (w:=37) 0x2eeee55554 0x62160 w37 T19 W37
  · exact of_codes (t:=25) (w:=29) 0x2abaea9040040 0x1d90150 w29 T25 W29
  · exact of_codes (t:=27) (w:=27) 0x2eeeeee5555554 0x6dc14c0 w27 T27 W27
  · exact of_codes (t:=23) (w:=33) 0x2bbb95550000 0x2a4886 w33 T23 W33
  · exact of_codes (t:=15) (w:=51) 0x2ffe4410 0x8d4 w51 T15 W51
  · exact of_codes (t:=13) (w:=61) 0x2aa9110 0x1a08 w61 T13 W61
  · exact of_codes (t:=65) (w:=13) 0x1aaaaaaaaaaaaaaaa 0x6ac194c0ca9fca60 w13 T65 W13
  · exact of_codes (t:=27) (w:=33) 0x2eeeeee5555554 0x6dc14c0 w33 T27 W33
  · exact of_codes (t:=25) (w:=43) 0x2abaea9040040 0x1d90150 w43 T25 W43
  · exact of_codes (t:=71) (w:=17) 0x2ffafeeeafaa955555555555000000000000 0x1f5b502c9460d19d60 w17 T71 W17
  · exact of_codes (t:=65) (w:=19) 0x1aaaaaaaaaaaaaaaa 0x6ac194c0ca9fca60 w19 T65 W19
  · exact of_codes (t:=31) (w:=41) 0x2eeeeeee55555554 0x1f28a320 w41 T31 W41
  · exact of_codes (t:=89) (w:=15) 0x2fffbbeeeebbaaa955555555555555000000000000000 0x5e471206a939b0255e32c0 w15 T89 W15
  · exact of_codes (t:=67) (w:=21) 0x5feea75f2d5854aff0c889ea1406c68f4 0x2edb74959f1279bc w21 T67 W21
  · exact of_codes (t:=25) (w:=57) 0x2abaea9040040 0x1d90150 w57 T25 W57
  · exact of_codes (t:=35) (w:=41) 0x2fbbba955555000000 0x1d82b0c90 w41 T35 W41
  · exact of_codes (t:=77) (w:=21) 0x2ffffeafeaaaa95555555555550000000000000 0x3ad3607298b023532c0 w21 T77 W21
  · exact of_codes (t:=51) (w:=33) 0x2eeeeeeeeeeee5555555555554 0x6b4cf01536300 w33 T51 W33

#print axioms certified

end HadamardMod128CensusExtra
