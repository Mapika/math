import Unsolved.Papers.HadamardJoinedMasks

/-!
# Thirteen explicit joined matrices modulo 128

Each word stores the negative positions of a cyclic sequence. A multiplier
orbit certificate verifies its autocorrelations. Construction also
checks the sixteen cross-block products.
-/

namespace HadamardMod128JoinedSeeds
open HadamardJoinedMasks HadamardModular
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def w280 : Fin 4 → ℕ :=
  ![0xd0a2478c3b3568d0a6478c1b35e8d0a2479c1b3568d2a2478c1b7568d0a24f8c1b3568,
    0xdae45f183b7dabc2266f947965edf2ae0d9cbf55e192b6cbbc3377f956864fde2bf1c8,
    0x271da973e5c3952f5d9973a5cb930f55b97361cb972f4d3953e5c9872b5db931e54b97,
    0x2e5cb972c5cb962e58b972e5cb162e5cb962e5cb962c5cb972e58b962e5cb172e5cb97]

private theorem c280_439 : valid 280 439 w280 :=
  valid_of_cover 280 439 w280 23 207
    [(1,12), (2,12), (3,12), (4,12), (5,6), (6,12), (7,4), (8,12), (10,6), (11,12), (12,12), (13,12), (14,4), (15,6), (17,12), (20,3), (21,4), (22,12), (24,12), (26,12), (28,4), (29,12), (30,6), (35,2), (39,12), (40,3), (41,12), (55,6), (56,4), (60,3), (70,2), (77,4), (85,6), (105,2), (119,4), (120,3), (140,1), (154,4)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def w439 : Fin 4 → ℕ :=
  ![0x0,
    0x0,
    0x120945936573825a38332f4ac45833881b801f5f5cae35dcf42527d41b5bd0c4538ac50507fe27ee33e5dcad0b33e3a5be3159365d6fb6,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe]

private theorem c439_280 : valid 439 280 w439 :=
  valid_of_cover 439 280 w439 5 88
    [(1,219), (3,219)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order2876 : HasMH 128 2876 :=
  construct w280 w439 c280_439 c439_280 (by decide +kernel)

#print axioms order2876

private def w31 : Fin 4 → ℕ :=
  ![0x68958737,
    0x68958737,
    0x167c6ea0,
    0x4612916]

private theorem c31_832 : valid 31 832 w31 :=
  valid_of_cover 31 832 w31 2 16
    [(1,5), (3,5), (5,5), (7,5), (11,5), (15,5)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def w832 : Fin 4 → ℕ :=
  ![0x105882c41620b104882c41620b105883c41620b105882c40620b105882c41621b105882c41620b115882c41620b105892c41620b105882c41620b105882c41620b105882c41620b005882c41620b105982c41620b105882c41620b105882c41720b105882c41620b,
    0xfcd7e6bf35f9afcd7e6bf35f9afcd7e7bf35f9afcd7e6bf35f9afcd7e6bf35f9afcd7e6bf35f9afdd7e6bf35f9afcd7f6bf35f9afcd7e6bf35f9afcd7e6bf35f9afcd7e6bf35f9afcd7e6bf35f9afcd7e6bf35f9afcd7e6bf35f9afcd7e6bf35f9afcd7e6bf35f9a,
    0x5c5ae2d716b8b5c5ae2d716b8b5c5ae3d716b8b5c5ae2d716b8b5c5ae2d716b9b5c5ae2d716b8b5d5ae2d716b8b5c5af2d716b8b5c5ae2d616b8b5c5ae2d716a8b5c5ae2d716b8b5c5ae2d716b8b5c5be2d716b8b5c5ae2c716b8b5c5ae2d717b8b5c5ae2d716b8a,
    0xb3fd9fecff67fb3ed9fecff67fb3fd9eecff67fb3fd9fecef67fb3fd9fecff67fb3fd9fecff67fb2fd9fecff67fb3fd8fecff67fb3fd9fedff67fb3fd9fecff77fb3fd9fecff67fa3fd9fecff67fb3fd9fecff67fb3fd9ffcff67fb3fd9fecff67fb3fd9fecff67f]

private theorem c832_31 : valid 832 31 w832 :=
  valid_of_cover 832 31 w832 3 555
    [(1,48), (2,24), (4,12), (5,48), (7,48), (8,6), (10,24), (11,48), (13,16), (14,24), (16,6), (17,48), (19,48), (20,12), (22,24), (23,48), (26,8), (28,12), (29,48), (32,3), (34,24), (38,24), (40,6), (44,12), (46,24), (52,4), (56,6), (58,24), (64,3), (65,16), (68,12), (76,12), (80,6), (88,6), (92,12), (104,2), (112,6), (116,12), (128,3), (130,8), (136,6), (152,6), (160,3), (184,6), (208,2), (224,3), (232,6), (256,3), (260,4), (272,6), (416,1), (448,3), (520,2), (544,3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order3452 : HasMH 128 3452 :=
  construct w31 w832 c31_832 c832_31 (by decide +kernel)

#print axioms order3452

private def w91 : Fin 4 → ℕ :=
  ![0x596cc77e0a909d07ae3169b,
    0x31bd6438878aa96f7f922f2,
    0x30bd6030868aa96e3d90272,
    0x4f469fef78755e91826dd8d]

private theorem c91_928 : valid 91 928 w91 :=
  valid_of_cover 91 928 w91 4 23
    [(1,6), (2,6), (3,6), (5,6), (7,6), (9,6), (11,6), (13,3), (14,6), (15,6), (17,6), (19,6), (22,6), (34,6), (38,6), (39,3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def w928 : Fin 4 → ℕ :=
  ![0x1dda4471eed2238776911c3bb488e1dda4470eed2238776911c3bb498e1dda4570eed2238776911d3bb488e1dda4470fed2238776911c3bb488e1ddb4470eed3238776911c3bb489e1dda4470eed2239776911c3bb488e1dda4470efd2238777911c3bb588e1dda5470eed2338776911c3bb488f,
    0xe377fbef1bbfdf78ddfefbc6eff7de367fbef1bafdf78ddeefbc6eff7de377faef1bbfde78ddfefac6eff7de377fbef0bbfdf78cdfefbc6eff7de376fbef1bbfdf78ddfefbc6eff6de377fbef1bbfdf78ddfefbc6eff7de277fbef1bbfdf78ddfefbc6eff7de377ebef1bbfcf78ddfeebc6eff7c,
    0x835353e51a9a9f20d4d4f906a6a7c835353e41a9a9f20d4d4f906a6b7c835353e41a9a9f20d4d4f906a6a7c835353e41a9a9f20d4d4f906a6a7c835353e41a9b9f20d4d4f906a6a7c835353e41a9a9f30d4d4f906a6a7c835353e41b9a9f20d5d4f906a7a7c835353e41a9a9f20d4d4f906a6a7d,
    0x900000041000002010000100100008001000400010020000101000000080000014000000200000011000000800000040100002001000100000008000100400001020000001000000180000005000000210000010100000801000040010002000100100000008000000400000120000001]

private theorem c928_91 : valid 928 91 w928 :=
  valid_of_cover 928 91 w928 83 123
    [(1,56), (2,28), (3,56), (4,14), (5,56), (6,28), (7,56), (8,14), (9,56), (10,28), (12,14), (14,28), (15,56), (16,7), (18,28), (20,14), (21,56), (24,14), (27,56), (28,14), (29,8), (30,28), (32,7), (36,14), (40,14), (42,28), (48,7), (54,28), (58,4), (60,14), (64,7), (80,7), (84,14), (108,14), (116,2), (120,14), (128,7), (145,8), (232,2), (240,7), (256,7), (290,4), (464,1), (580,2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order4076 : HasMH 128 4076 :=
  construct w91 w928 c91_928 c928_91 (by decide +kernel)

#print axioms order4076

private theorem c280_823 : valid 280 823 w280 := by
  intro s hs
  have h := c280_439 s hs
  change ((∑ k, HadamardMaskCheck.autocorr 280 (w280 k) s) + 4*823) % 128 = 0
  omega

private def w823 : Fin 4 → ℕ :=
  ![0x0,
    0x0,
    0x173a5b9c23df82a5585aa2be94498827228137dd8c1ddae9c62124c685841d6b1d5994161b3ab7a6c1b017f3f699fcc3f0794d174d61f03cc066903017f27c9a12a32797d665472947de5e9cdb7b9c68a447ce44137ebb1bee6dd682baa5e55abe043bc625a316,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe]

private theorem c823_280 : valid 823 280 w823 :=
  valid_of_cover 823 280 w823 2 412
    [(1,411), (3,411)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order4412 : HasMH 128 4412 :=
  construct w280 w823 c280_823 c823_280 (by decide +kernel)

#print axioms order4412

private def w1271 : Fin 4 → ℕ :=
  ![0x69969669d32d2cd3a65a59a74cb4b35e9969669d32d2cd3a65a19a74cb4b36e9969669d32d2cd3a65a59a74cb4b30e9969669d12d2cd3a65a59a74cb4b3ce9969669d32d2cd3a65a59a74cb4b24e9969669d32d2cd3a65e59a74cb4b14e9969669d32d2cd3a65259a74cb4b34e9969669d32d2cd3a64a59a74cb4bb4e9969669d32d2cd3a65a59a74cb4a34e9969669d32d2cd3a61a59a74cb4934e9969669,
    0x7b9fd7fff77fafffee7f7fffdcfebfffb9fd7fff7bfafffee7f1fffdcfebfffb9fd7fff73fafffee7fdfffdcfebfbfb9fd7fff53fafffee7f5fffdcfebfffb9fd7fff73fafffee7f5fffdcfebfffb9fd7ffff3fafffee7f5fffdcfebdffb9fd7fff73fafffee775fffdcfebfffb9fd7fff73fafffee7f5fffdcfebfffb9fd7fff73fafffee7f5fffdcfebfffb9fd7fff73fafffee7f5fffdcfebfffb9fd7ff,
    0x7ee8e880fdd1d101fba3a203f7474417ee8e880fdd1d101fba3a203f7474427ee8e880fdd1d101fba3a203f7474407ee8e880fdd1d101fba3a203f7474487ee8e880fdd1d101fba3a203f7474407ee8e880fdd1d101fba7a203f7474407ee8e880fdd1d101fba3a203f7474407ee8e880fdd1d101fba3a203f7474c07ee8e880fdd1d101fba3a203f7474407ee8e880fdd1d101fba3a203f7474407ee8e880,
    0x5763e680aac7cd015d8d9a02bb1f3405763e680a6c7cd015d8b9a02bb1f3405763e680bec7cd015d879a02bb1f3005763e6808ec7cd015d9f9a02bb1f3405763e680eec7cd015daf9a02bb1f3405763e6802ec7cd015d8f9a02bb1f1405763e681aec7cd015d0f9a02bb1f7405763e682aec7cd015d8f9a02bb1f3405763e684aec7cd015f8f9a02bb1f3405763e688aec7cd015d8f9a02bb1f3405763e69]

private theorem c1271_156 : valid 1271 156 w1271 :=
  valid_of_cover 1271 156 w1271 35 690
    [(1,40), (2,40), (3,40), (4,40), (5,40), (6,40), (7,40), (8,40), (9,40), (10,40), (11,40), (12,40), (13,40), (14,40), (15,40), (16,40), (18,40), (20,40), (21,40), (22,40), (23,40), (24,40), (25,40), (27,40), (30,40), (31,40), (41,5), (44,40), (48,40), (50,40), (60,40), (69,40), (123,5), (205,5), (287,5), (451,5), (615,5)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def w156 : Fin 4 → ℕ :=
  ![0x0,
    0x404000205004a1a41000118a2420c0644017,
    0x1,
    0xfffbfbfffdfaffb5e5befffee75dbdf3f9bbfe8]

private theorem c156_1271 : valid 156 1271 w156 :=
  by decide +kernel

theorem order5708 : HasMH 128 5708 :=
  construct w1271 w156 c1271_156 c156_1271 (by decide +kernel)

#print axioms order5708

private def w551 : Fin 4 → ℕ :=
  ![0x10000000000000080001000020000400000000100000000000000000010000000000000080000000000000000008000000002000040000800010000000000000080000,
    0x30af2615e6c2bcd857930af2615e4c2bc98579b0af2615e6c2bcd8579b0af2615e6c2bcd857930af3615e6c2bcd857930af3615e4c2bc9857930af2615e6c2bcd857930af3,
    0x200004000000000000000000000008000000002000040000800000000200004000000001000020000400000000100000000000000000000000200004000000000,
    0x30af3615e4c2bc98579b0af3615e6c2bcd857930af3615e4c2bc9857930af3615e4c2bc98579b0af2615e4c2bc98579b0af2615e6c2bcd8579b0af3615e4c2bc98579b0af3]

private theorem c551_887 : valid 551 887 w551 :=
  valid_of_cover 551 887 w551 4 138
    [(1,126), (2,126), (11,126), (13,126), (19,14), (29,9), (38,14), (58,9)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def w887 : Fin 4 → ℕ :=
  ![0x421490730c6152e5e41a16d436249bc33a82047cc023df2755b395d24d78ea40f1b8dd51d10353bb0b0540c1fa2ff596e62768b1ad367b21934a72e91b9896500ba07cfd5f2f22353f747544e270fda8e14db45632551b043bfcc1dfbea33c26db93d497a7d858b579cf31f6d7bde,
    0x1,
    0x421490730c6152e5e41a16d436249bc33a82047cc023df2755b395d24d78ea40f1b8dd51d10353bb0b0540c1fa2ff596e62768b1ad367b21934a72e91b9896500ba07cfd5f2f22353f747544e270fda8e14db45632551b043bfcc1dfbea33c26db93d497a7d858b579cf31f6d7bde,
    0x1]

private theorem c887_551 : valid 887 551 w887 :=
  valid_of_cover 887 551 w887 2 444
    [(1,443), (5,443)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order5752 : HasMH 128 5752 :=
  construct w551 w887 c551_887 c887_551 (by decide +kernel)

#print axioms order5752

private def w688 : Fin 4 → ℕ :=
  ![0xfffefffefffefffefffefffffffefffefffefffffffefffefffefffefffefffefffefffefffefffefffefffefffffffffffefffefffefffefffefffefffffffefffefffefffefffefffefffffffefffffffefffeffff,
    0xfffefffefffefffefffefffefffffffefffefffefffefffefffefffefffefffefffefffffffefffefffefffefffefffefffefffffffefffffffffffffffefffefffefffffffefffefffefffefffefffefffefffeffff,
    0x1000100010001000100010000000100010001000100010001000100010001000100000001000100010001000100010001000000010000000000000001000100010000000100010001000100010001000100010000,
    0xfffffffffffefffffffefffefffefffffffffffefffffffefffffffffffffffffffffffefffefffefffffffffffefffefffffffefffffffefffefffefffefffffffefffefffffffffffefffefffffffefffffffffffe]

private theorem c688_751 : valid 688 751 w688 :=
  valid_of_cover 688 751 w688 11 563
    [(1,28), (2,14), (3,28), (4,14), (5,28), (6,14), (7,28), (8,7), (9,28), (10,14), (12,14), (13,28), (14,14), (16,7), (18,14), (21,28), (23,28), (24,7), (26,14), (27,28), (28,14), (32,7), (36,14), (39,28), (42,14), (43,4), (46,14), (48,7), (49,28), (54,14), (56,7), (72,7), (73,28), (78,14), (86,2), (92,14), (96,7), (98,14), (108,14), (112,7), (144,7), (146,14), (172,2), (184,7), (215,4), (216,7), (344,1), (430,2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def w751 : Fin 4 → ℕ :=
  ![0x1,
    0x1,
    0x131b429f314883eb1e533490950be88a47ed725f4a25c3009226448fb981d09c753abdf63e0c22fe71d94967e51e55558758196d647180bbcf839042a351c6f47e620edd9bb6ff3c5bad05b1481daee82f56f6d33587283eed7306bd2736,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe]

private theorem c751_688 : valid 751 688 w751 :=
  valid_of_cover 751 688 w751 2 376
    [(1,375), (3,375)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order5756 : HasMH 128 5756 :=
  construct w688 w751 c688_751 c751_688 (by decide +kernel)

#print axioms order5756

private def w436 : Fin 4 → ℕ :=
  ![0xbb921df03508811351a49190919445096610314c1103143d1515152aa0c22818036011803871212130441608d148020115805a0010000,
    0xba921cf13418901340b49181919444087610215d0002142d1404043bb1d22918137100813870313130440708d059021014904a1010100,
    0xfffefffeffeeefffffeefffefff6efefeefeffeeffeffeffffffffaeeeeeeefeefeeffeefeffefeffceefeeeffeeeeefffeefeeefeeef,
    0xefeeefefeffeffeefffeeeffeee6efeffeeefeffffefeefeefffffbffffeefeefeffffefeeeffefeeceeffeeefffeeffeffefefeeefee]

private theorem c436_1051 : valid 436 1051 w436 :=
  valid_of_cover 436 1051 w436 3 291
    [(1,54), (2,27), (4,27), (8,27), (11,54), (16,27), (17,54), (22,27), (29,54), (32,27), (34,27), (58,27), (109,2), (218,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def w1051 : Fin 4 → ℕ :=
  ![0x31ad7319d4e1a83949de07a9262ef429db791d53af913779a7d7e20200deb26c0831c168b94c8cf066146db8b594d168668149c007f2fab2faee1d1231e6825eaf2ab0a85be9873b74788a0b2a0b01ffc6d7e99e974d652e249d799f0cecd62e97c73efc9b284ffbfb8141a6113760a354761246bd08b9b6a1f846d63ea78d467314a72,
    0x31ad7319d4e1a83949de07a9262ef429db791d53af913779a7d7e20200deb26c0831c168b94c8cf066146db8b594d168668149c007f2fab2faee1d1231e6825eaf2ab0a85be9873b74788a0b2a0b01ffc6d7e99e974d652e249d799f0cecd62e97c73efc9b284ffbfb8141a6113760a354761246bd08b9b6a1f846d63ea78d467314a72,
    0x1,
    0x0]

private theorem c1051_436 : valid 1051 436 w1051 :=
  valid_of_cover 1051 436 w1051 5 841
    [(1,525), (2,525)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order5948 : HasMH 128 5948 :=
  construct w436 w1051 c436_1051 c1051_436 (by decide +kernel)

#print axioms order5948

private def w86 : Fin 4 → ℕ :=
  ![0x2fbbeaeaafeeaffefebbae,
    0x3ffffffffffffffffffffe,
    0x2aaaaaaaaaaaaaaaaaaaaa,
    0x202aa2a08820a2280800a8]

private theorem c86_1473 : valid 86 1473 w86 :=
  valid_of_cover 86 1473 w86 9 67
    [(1,21), (2,21), (3,21), (4,21), (43,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def w1473 : Fin 4 → ℕ :=
  ![0x1,
    0x1b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6,
    0x1bedbffbedb6dbfdfffbeffefbfdb6fb6db7dbedfedf7dbfdbfdf6ffeffedbefbfffffb7fbedbfff6dfeff7fb7fbedb6fbedb6ff6ffedf6dffdb6dfffbedbfdbfdf7df6db6dbeff7dfedbeffedb7df7fbeff7dbedb6fb7dbffb6dbedbffbfffedbfdfeffffbfdf6fbedf7dfffb6fbffb7df6fbffffff7df7dbfdbffbedb7fffdb7ff7fb6ff6ffffbeffffbedfedf6fb7ff6dbffbedfedb6dbefbffb6fb6ff7dbfdbfdf7fb7fbfdffffefffdbefb6fbedb7dbfffffbedbffbf,
    0x8009208000009049208248209000200001008048041009009040248248008209249201208009240048241201208000208000240248040049000049208009009041040000008241048008248001041208241008000201009200008009209248009048249209040208041049200209201040209249241041009009208001249001241200240249208249208048040201240009208048000008209200200241009009041201209049248249008200208001009249208009209]

private theorem c1473_86 : valid 1473 86 w1473 :=
  valid_of_cover 1473 86 w1473 5 884
    [(1,490), (2,490), (3,245), (6,245), (491,2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order6236 : HasMH 128 6236 :=
  construct w86 w1473 c86_1473 c1473_86 (by decide +kernel)

#print axioms order6236

private def w1420 : Fin 4 → ℕ :=
  ![0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
    0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
    0xffffffffffffffffffffffffffffffffffefffffffffffffffffffefffffffffeffffeffffffffffffffefffffffffffffffffffeffffeffffeffffffffffffffefffffffffeffffffffffffffefffffffffeffffeffffefffffffffffffffffffefffffffffeffffefffffffffefffffffffeffffefffffffffffffffffffeffffeffffefffffffffeffffeffffffffffffffefffffffffeffffeffffefffffffffeffffeffffeffffeffffeffffeffffe,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe]

private theorem c1420_199 : valid 1420 199 w1420 :=
  valid_of_cover 1420 199 w1420 3 947
    [(1,140), (2,140), (4,140), (5,70), (7,140), (10,35), (11,140), (14,140), (19,140), (20,35), (28,140), (35,70), (70,35), (71,4), (140,35), (142,4), (284,4), (355,2), (710,1), (781,4)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def w199 : Fin 4 → ℕ :=
  ![0x0,
    0x0,
    0x1,
    0x6de6a96dd8977ce7e281c27a2ba1bc7eb818c116e4496a9849]

private theorem c199_1420 : valid 199 1420 w199 :=
  valid_of_cover 199 1420 w199 2 100
    [(1,99), (3,99)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order6476 : HasMH 128 6476 :=
  construct w1420 w199 c1420_199 c199_1420 (by decide +kernel)

#print axioms order6476

private def w912 : Fin 4 → ℕ :=
  ![0x100010001008100010001000140010001000100210001000100011001000100010009000100010001040100010001000300010001000101010001000100018001000100010041000100010001200100010001001100010001000108010001000100050001000100010201000100010000,
    0xdfedb7df7ffedf6ff6dbefbeff6fb7fb6df6dfffb7dbfdb6fbefffdbedfedb7df7ffedf6ff6dbefbfff6fb7fb6df7dfefb7dbfdb6fbefffdbedfedb6df7ffedf6ff6dbefbfff6fb6fb6df7dfffb6dbfdb6fbeffedbedfedb7df6ffedf6ff6dbefbfff6fb7fb6df7dfffb7dbedb6fbefffdbe,
    0x414c040a498559a0a60205a4c22cd0520102d260166829818168308a3415c040b498459b0a61205a4c23cd0430102d261166829808179308b3404c040b488458a0a70204a4c22cd0530002d361166828808069308b3414c040b498449a0a60215a4c22cc0531102c261066829808169208b3,
    0x4812105164904034011820a2403012108400593010190052083c901804902114165804124000821b2412013008510582011090142092c910805802004174805024110830b2502002009410492000091042182c800814803104064814025010920b3402112018411592110080043082d9008]

private theorem c912_871 : valid 912 871 w912 :=
  valid_of_cover 912 871 w912 35 443
    [(1,36), (2,18), (3,36), (4,18), (5,36), (6,18), (8,18), (9,36), (10,18), (12,18), (13,36), (15,36), (16,18), (17,36), (18,18), (19,4), (20,18), (23,36), (24,9), (26,18), (29,36), (30,18), (32,18), (34,18), (36,18), (38,2), (39,36), (41,36), (46,18), (48,9), (52,18), (57,4), (58,18), (59,36), (72,9), (76,2), (78,18), (82,18), (95,4), (96,9), (104,18), (114,2), (116,18), (118,18), (152,2), (190,2), (228,2), (247,4), (285,4), (304,2), (323,4), (380,2), (456,1), (494,2), (570,2), (646,2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def w871 : Fin 4 → ℕ :=
  ![0x108000000000000020400000000400008000000000804000240008000000002200000000000080000200000000000000000400400a0000000004000000000004000000100000802080800000000000000000000000000000000000000000000200000000800000000003,
    0x108000000000000020400000000400008000000000804000240008000000002200000000000080000200000000000000000400400a0000000004000000000004000000100000802080800000000000000000000000000000000000000000000200000000800000000003,
    0x0,
    0x7fffffef7fffffffffffffdfbffffffffbffff7fffffffff7fbfffdbfff7ffffffffddffffffffffff7ffffdfffffffffffffffffbffbff5fffffffffbfffffffffffbffffffefffff7fdf7f7ffffffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffffffc]

private theorem c871_912 : valid 871 912 w871 :=
  by decide +kernel

theorem order7132 : HasMH 128 7132 :=
  construct w912 w871 c912_871 c871_912 (by decide +kernel)

#print axioms order7132

private def w1030 : Fin 4 → ℕ :=
  ![0x20280a0280a0280a0280a0280a8280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0080a0280a0280a0280a0280a02c0a0280a0280a0280a0280a0280a0280a0280a0280a0280a0281a0280a0280a0280a0280a028080280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0a80a0280a0280a0280a0280a03,
    0x2108421084210842108421084a108421084210842108421084210842108421084210842108423084210842108421084210842108421084210842108421084210042108421084210842108421084210842108421084210842108621084210842108421084210842108421084210842108421084290842108421084210842108421,
    0x8822088220882208822088220082208822088220882208822098220882208822088220882208a22088220882208822088220882208822088220882208822088220882208822088220882208822088220882208822088220882228822088220882208822088220c822088220882208822088220802208822088220882208822089,
    0x327c9f27c9f27c9f27c9f27c9fa7c9f27c9f27c9f27c9f27c9f37c9f27c9f27c9f27c9f27c9f25c9f27c9f27c9f27c9f27c9f2789f27c9f27c9f27c9f27c9f27c9f27c9f27c9f27c9f27c9f27c8f27c9f27c9f27c9f27c9f27c9d27c9f27c9f27c9f27c9f27c9f67c9f27c9f27c9f27c9f27c9f2fc9f27c9f27c9f27c9f27c9f27]

private theorem c1030_757 : valid 1030 757 w1030 :=
  valid_of_cover 1030 757 w1030 99 489
    [(1,102), (2,102), (3,102), (4,102), (5,102), (8,102), (9,102), (10,102), (13,102), (16,102), (103,2), (206,2), (309,2), (412,2), (515,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def w757 : Fin 4 → ℕ :=
  ![0x0,
    0x0,
    0x0,
    0x1fbdffffffffffffffffffffffeffffffffffff7fffffffffffffffeffffffffffffeff7ffffeffffffffbeffbbfffffff7fffffffffffff6ffffd7ffeffffffbffffff7feffffffff7fffffbfffffffffffffffffeffffffeffffbffffffc]

private theorem c757_1030 : valid 757 1030 w757 :=
  by decide +kernel

theorem order7148 : HasMH 128 7148 :=
  construct w1030 w757 c1030_757 c757_1030 (by decide +kernel)

#print axioms order7148

private def w95 : Fin 4 → ℕ :=
  ![0x7fdcebfadd3dcf27b8e6f58c,
    0x4f71d9ea1bbd636fea7cf52c,
    0x7bdee7bded7bdeb7bde77bde,
    0x7ffdebfaddbdef2ffaf6f5ac]

private theorem c95_1752 : valid 95 1752 w95 :=
  valid_of_cover 95 1752 w95 4 24
    [(1,18), (2,18), (5,9), (7,18), (10,9), (14,18), (19,2), (38,2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def w1752 : Fin 4 → ℕ :=
  ![0x259348259348259348a593482593482593486593482593482593480593482593482593483593482593482593482d934825934825934821934825934825934827934825934825934824934825934825934825134825934825934825d34825934825934825b348259348259348258348259348259348259b482593482593482597482593482593482591482593482593482592482593482593482593c825934825934825930825934825934825936825934825934825935825934825934825934025934825934825934c25934825934825934a259348259348259348,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0xdb6db7db6db7db6db7db6db7db6db7db6db7db6db7db6db7db6db7fb6db7db6db7db6db7db6db7db6db7db6db7db6db7db6db7db6db7df6db7db6db7db6db7db6db7db6db7db6db7db6db7db6db7db6db7dbedb7db6db7db6db7db6db7db6db7db6db7db6db7db6db7db6db7db7db7db6db7db6db7db6db7db6db7db6db7db6db7db6db7db6db7db6fb7db6db7db6db7db6db7db6db7db6db7db6db7db6db7db6db7db6df7db6db7db6db7db6db7db6db7db6db7db6db7db6db7db6db7db6dbfdb6db7db6db7db6db7db6db7db6db7db6db7db6db7db6db7db6db6,
    0x10100010100010100810100010100010100410100010100010100010100010100010100110100010100010100090100010100010100010100010100010100030100010100010100000100010100010100010100010100010100014100010100010100012100010100010100010100010100010100010900010100010100010500010100010100010100010100010100010000010100010100010180010100010100010100010100010100010120010100010100010110010100010100010100010100010100010104010100010100010102010100010100010101]

private theorem c1752_95 : valid 1752 95 w1752 :=
  valid_of_cover 1752 95 w1752 11 1115
    [(1,72), (2,72), (3,72), (4,72), (5,72), (6,72), (7,72), (8,72), (9,72), (10,72), (12,72), (13,72), (14,72), (15,72), (16,72), (17,72), (18,72), (21,72), (24,72), (26,72), (28,72), (35,72), (37,72), (41,72), (73,2), (146,2), (219,2), (292,2), (365,2), (438,2), (584,2), (730,2), (876,1), (949,2), (1095,2), (1241,2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order7388 : HasMH 128 7388 :=
  construct w95 w1752 c95_1752 c1752_95 (by decide +kernel)

#print axioms order7388

end HadamardMod128JoinedSeeds
