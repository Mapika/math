import Unsolved.Papers.HadamardJoinedMasks
import Unsolved.Papers.HadamardMaskOrbit

/-!
# Four bordered modulus-128 seeds

The order-four border is a Goethals–Seidel array on the one-element
group. The joined-array theorem checks all cross terms from the row sums.
For the longer cyclic words, a common multiplier permutes the summands in
each autocorrelation; one shift from every orbit suffices.
-/

namespace HadamardMod128BorderedSeeds

open HadamardJoinedMasks HadamardModular HadamardMaskOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem valid_of_cover {n : ℕ} [NeZero n] (a : Fin 4 → ℕ) (g h : Fin n)
    (l : List (Fin n × ℕ)) (hu : g*h = 1)
    (hw : ∀ i : Fin n, (a 0).testBit (g*i).val = (a 0).testBit i.val ∧
      (a 1).testBit (g*i).val = (a 1).testBit i.val ∧
      (a 2).testBit (g*i).val = (a 2).testBit i.val ∧
      (a 3).testBit (g*i).val = (a 3).testBit i.val)
    (hc : covered g l = 2^n - 1)
    (ht : ∀ c ∈ l, fourScore n (a 0) (a 1) (a 2) (a 3) c.1.val % 128 = 124) :
    valid n 1 a := by
  have H := four_autocorr_of_cover 128 (a 0) (a 1) (a 2) (a 3) g h l (-4)
    hu hw hc (by simpa using ht)
  intro s hs
  specialize H s hs
  change ((∑ k, HadamardMaskCheck.autocorr n (a k) s.val) + 4 * 1) % 128 = 0
  rw [Fin.sum_univ_four]
  omega

private def w946 : Fin 4 → ℕ :=
  ![0x35fdddf7f5d9ffdfed7776557df4d57d7fd5d7c57779977d555ffff77ff7757f479f7fd77575d5d7f5f55fbfff7ddfdf7d5b75ffe5de5f3f5dfd77df71fdd7f7d3dd7ffd77d577dbddf7efefd53d7f5c5f75735ff7df17f5377ff677ffd155f75cf7755f5d5ed5f55d7df5437775ffdffd5d7f79ddfd6,
    0x2aaaabaa8aa2aa2aaaa8abeaaaaaaaaa8eaaaaaaaaaaaaaaabaa8a2eaaaabaaabaaaaaabaa8aaeaa2abaaaeaeaa2abaaa2aaaa2aaaa9aaaaaaabaaaaaaaa2abaaaaaeaaaabaa8aaaaaaaaaa8aaaaaaaaa8aaaaaa2abaa8aaaaa2aaaaaaaaaa2abba8aaeaa2aaaa8aaeaa2aaaaaaaeaaaabaaaaaaaa2aa,
    0x2b3485f8b252e7880f9a757a60c4b88206f70d0bcd613f31c1b8e356b7191a99302a75d5b9e617b7c95fc8747f6d85bdd313b6884a8f652b24c5ada703b38c1f99207a21c5ecf743a71d4bca353e35c4e99643f7d81a8e602e6dc0fc9242b6cd5f9f346f2dd0a8a247b2984bd8656a2591f8c253a3cc0,
    0x2aaaabaaaaa6aaaabaaaaaeaaaabaaaa8eaaaabaaaaaeaaaabaaaa2eaaaabaaaaaeaaaabaaa8aeaaaabaaaaaeaaaabaaa2aeaaaabaaaaaeaaaabaaaaaeaaaabaaaaaeaaaabaa2aaeaaaabaaaaaeaaaaba8aaaeaaaabaaaaaeaaaaba2aaaeaaaabaaaaaeaaaab8aaaaeaaaabaaaaaeaaaab2aaaaeaaaaa]

private theorem shifts946 : valid 946 1 w946 :=
  valid_of_cover w946 9 841
    [(1,105), (2,105), (3,105), (4,105), (6,105), (7,105), (11,21), (12,105), (13,105), (22,21), (33,21), (43,5), (44,21), (86,5), (172,5), (301,5), (473,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order3788 : HasMH 128 3788 :=
  construct w946 ![1,0,0,0] shifts946 (by decide +kernel) (by decide +kernel)

#print axioms order3788

private def w1038 : Fin 4 → ℕ :=
  ![0x1df0cf5874c61d27c619e5da7cf18b0df5d37d20c21fe2922df6d77da48e79f2df1ce39f0d639b58f5925de2c248338368e0d728e3c72df28a3926cb0db2de49e2465d64cb4c32d77873ca6c22861ca4c61d31833d72c269f7921935866ca78e0824c279e1d769a4da4cf7c66872cf49b49a6c318a29749658e29f6860d21922ca68,
    0x534d3c73c71cd3451473c71c51473c514f14714d1c73cd34f14f3453c73451c73c734d14d3cf3cf3c53453c51c53cf3cf3c71471cd3cd3451cd3c51cf14f1c73cd34714d14f1453cd14534d3cd1451c734d3cd3c71c53473c734f34d3cf14d3473451453473453cd14d3cd3471cf1c51cf1473471451473471c53cf1c73c734f346,
    0x24b3cba2bb68ace24822aa6ca4922fb492ed26c3cca6ab8e3e93eb24eb2a209b6ba6a2893caaafaaba0e24ab4cb0faafbaab69328acbbcb30ca8eb4dbed3e8b2ab4a2683cd3ed34ba8924e3ceb8824cb6a2cfa8fa69b4e32ba2e2af28abec28a32e34c20a26b30ebcc3cbaca329be9b0dbac36f22c30932a228b0bba8b6ea2e3ee32,
    0x24b2cba6ba69acb24926ba69a4926ba492e92692c9a6bacb2e92eb24ba6b249a6ba6b2c92cbaebaeba4b24aa49a4baebaeba69269acbacb249acba49ae92e9a6ba4b2692c92e924bac924b2cbac9249a6b2cbacba69a4f26ba6b2eb2cbae92cb26b24924b26b24bac92cbacb269ae9a49ae926b26924926b269a4bae9a6ba6b2eb26]

private theorem shifts1038 : valid 1038 1 w1038 :=
  valid_of_cover w1038 13 559
    [(1,86), (2,86), (3,86), (4,86), (5,86), (6,86), (7,86), (9,86), (12,86), (14,86), (23,86), (28,86), (173,1), (346,1), (519,1), (692,1), (865,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order4156 : HasMH 128 4156 :=
  construct w1038 ![0,1,1,1] shifts1038 (by decide +kernel) (by decide +kernel)

#print axioms order4156

private def w1114 : Fin 4 → ℕ :=
  ![0x155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554,
    0x5f175761455559d65b494556577fd7c56a1d35d407d1bc515051555519c7156d4fd7445557f4b467d5433c4d1d107dd5f415c4155511d3d46674b1d1df511551325755755c765854b9155d90d7f553551595dd7555575575d77457c55593154411555454174156377110755511573a11416d714755f5d5b6513d58c4950575654f557dd1424dd355499456,
    0x25b0e97624d9218defb4b8536772fcb88eaac33ec0ff9be1070b01442abc6056d6ac6666356b6a063d542280d0e087d9ff037cc355711d3f4ee6ca1d2df7b1849b246e970da72d874bb126c90c6f7da5c29b3b97e5c4755619f607fcdf0838580a2155e302b6b5633331ab5b5031eaa1140687043ecff81be61aab88e9fa773650e96fbd8c24d92374b86d2,
    0x26baabfaa099ab8deaaca883a332e8a88eaac32ec2afaaa18e8a22882aaa2286aaaee66aaa6a2a8a2cdeaaa8f0e8a689eb03ee8ad03b2baaaae2ea3c28f3a8aebb2c2abb8aa6ada30bba2a880e6bafae8a8bab97e1c83fa638e2abeafe8a2a8a0a2026eb22bead632aa0ab5af0b9eaab348ea622becaf8aaeaaaaaaaebeabbb2f2ea6faaa822bba320b82ca]

private theorem shifts1114 : valid 1114 1 w1114 :=
  valid_of_cover w1114 15 817
    [(1,139), (2,139), (3,139), (4,139), (5,139), (6,139), (7,139), (8,139), (557,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order4460 : HasMH 128 4460 :=
  construct w1114 ![0,1,1,1] shifts1114 (by decide +kernel) (by decide +kernel)

#print axioms order4460

private def w1498 : Fin 4 → ℕ :=
  ![0x1800008182840288000028022208180840810024029008402092a40080000001002200802220a18000029028000982a202902a404082a208902a400982a608180000a900a60010026000802600082a00818206081802202082040290082088802408982a00288020001c0840a0020408882a00a002a2001020202880020a080a202980a408800800a100820a18080081822002100a6089028008982a6088808608802000880280008020002180240a982860a000820218282088,
    0x1f577d59fd77f5df567d59f567f59fd77d5dfd77d5df577d5df567f5df567d59f577d59f567f59fd77d59f577f59f577f59f577f5df567f59fd77f5df577f5dfd77d59fd77d5df577d5df567d5df567f59fd77f5dfd77d59f567f5df577d59fd67d5dfd77f59f567d59f577d5dfd67f5dfd67f59fd67f59f577f59f567d59fd67d59f577d5dfd67d59fd77d59fd77d59fd77f59f577d5dfd77f59fd77f5dfd67d5dfd67f59fd67f59f567f59f577d5dfd77f5dfd67d59f577f59fd6,
    0x2802200880220888022000820a008822a0828222082822a0828022002800200282220828002088800a00a82220088022088822208282020008002008802a000802a08280020888202002822a088822210a820a0008202002820a0028022080822a008800a00a802a00a820200a800a00a800a08a8002080822a00a80020028202082800200b820208080020028222080822a008800a082800a08a822a08282024088222080820a08a822200a8002080822a000822200a822a00a82,
    0x2bbeaefabbeaefabbeaefabbeae7abbeaefabbeaefabbeaefabbebefabbeaefabbeaefabbeaefabbeaefabbeaefabbeaefabbeaefabfeaefabbeaefabbeaefabbeaefabbeaefabbeaefabbeaefabbeaefabbeaefabbeaefabbeaefabbeacfabbeaefabbeaefabbeaefabbeeefabbeaefabbeaefabbeaefabb6aefabbeaefabbeaefabbeaefabbeaefabbeaefabbeaefabbeaef8bbeaefabbeaefabbeaefabbeaefabbeaefabbeaefabbeaefabbeaefabbeaefabbeaefabbeaefabbe]

private theorem shifts1498 : valid 1498 1 w1498 :=
  valid_of_cover w1498 9 333
    [(1,159), (2,159), (3,159), (4,159), (5,159), (6,159), (7,53), (10,159), (14,53), (15,159), (28,53), (35,53), (107,3), (214,3), (321,3), (642,3), (749,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order5996 : HasMH 128 5996 :=
  construct w1498 ![0,1,1,1] shifts1498 (by decide +kernel) (by decide +kernel)

#print axioms order5996

end HadamardMod128BorderedSeeds
