import Unsolved.Papers.HadamardMod128ProductJoined

/-!
# Joined sign matrices for additional orders modulo 128

The cyclic words encode negative positions. At orders 1740 and 5196,
the first group is a product of two cyclic groups of order three and
a cyclic prime-order group.
-/

namespace HadamardMod128CensusJoined
open HadamardModular HadamardJoinedMasks
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def words156_279 : Fin 4 → ℕ :=
  ![0x0, 0x404000205004a1a41000118a2420c0644017, 0x1, 0x404000205004a1a41000118a2420c0644017]

private theorem cert_words156_279 : valid 156 279 words156_279 :=
  by decide +kernel

private def slices279 (k : Fin 4) (x : Fin 3 × Fin 3) : ℕ :=
  ![![![0x7ffffffe, 0x7fffffff, 0x7fffffff], ![0x7fffffff, 0x0, 0x0], ![0x7fffffff, 0x0, 0x0]], ![![0x1, 0x7ffffffe, 0x7ffffffe], ![0x7ffffffe, 0x0, 0x0], ![0x7ffffffe, 0x0, 0x0]], ![![0x7fffffff, 0x1, 0x1], ![0x1, 0x7ffffffe, 0x7ffffffe], ![0x1, 0x7ffffffe, 0x7ffffffe]], ![![0x1, 0x0, 0x0], ![0x0, 0x7ffffffe, 0x7ffffffe], ![0x0, 0x7ffffffe, 0x7ffffffe]]] k x.1 x.2

private theorem corr279 : HadamardJoinedArrays.compensates (fun k => HadamardProductMasks.signs (m:=128) (n:=31) (slices279 k)) 156 :=
  HadamardMod128ProductJoined.check_slices slices279 3 21 [(1,30)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order1740 : HasMH 128 1740 :=
  construct_with_right_cyclic (fun k => HadamardProductMasks.signs (m:=128) (n:=31) (slices279 k)) words156_279 ![99, 37, 97, 37]
    (by simp) (fun k => HadamardProductMasks.isSign (slices279 k)) corr279 cert_words156_279
    (by simp_rw [HadamardProductMasks.sum_eq]; decide +kernel) (by decide +kernel)

private def words103_424 : Fin 4 → ℕ :=
  ![0x1, 0x16380e9115bd964257768fe396, 0x16380e9115bd964257768fe396, 0x69c7f16eea4269bda889701c69]

private theorem cert_words103_424 : valid 103 424 words103_424 :=
  valid_of_cover 103 424 words103_424 2 52 [(1,51), (3,51)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words424_103 : Fin 4 → ℕ :=
  ![0x100000001000001000100010101010100010000010101010000010100000000010100010000000000010001000101000101010001, 0x1010000000000000000000000000000000101000000000001000000010101000001000000010001000000010000010000000000, 0x100010100010001000000000001000000000000000100000001000000000000000101000100000100000000000000000100, 0xfffffffefefefefefefffefefffefffffefefffffefefefffefffefffefffffffefefffffefefffefffffefffffffffffffefefeff]

private theorem cert_words424_103 : valid 424 103 words424_103 :=
  valid_of_cover 424 103 words424_103 15 311 [(1,26), (2,26), (3,26), (4,13), (5,26), (6,26), (7,26), (8,13), (10,26), (11,26), (12,13), (13,26), (14,26), (16,13), (20,13), (23,26), (28,13), (31,26), (32,13), (40,13), (53,2), (106,2), (159,2), (212,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order2108 : HasMH 128 2108 :=
  construct words424_103 words103_424 cert_words424_103 cert_words103_424 (by decide +kernel)

private def words487_206 : Fin 4 → ℕ :=
  ![0x1, 0x173e4bb8249f8ad1083183af94cce61614805f53940f99aa9375f4f1bd6917694270d05136aa660fd63505fed79798ccd60a3e73ef74ae06dbe22d8316, 0x0, 0x173e4bb8249f8ad1083183af94cce61614805f53940f99aa9375f4f1bd6917694270d05136aa660fd63505fed79798ccd60a3e73ef74ae06dbe22d8316]

private theorem cert_words487_206 : valid 487 206 words487_206 :=
  valid_of_cover 487 206 words487_206 2 244 [(1,243), (3,243)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words206_487 : Fin 4 → ℕ :=
  ![0x15555555555555555555555555d5555555555555555555555555, 0x3eebfabfffabbefefeeebaaebeebeffbeeeaeaebbfaaabfabeea, 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x3eebfabfffabbefefeeebaaebeebeffbeeeaeaebbfaaabfabeea]

private theorem cert_words206_487 : valid 206 487 words206_487 :=
  valid_of_cover 206 487 words206_487 7 59 [(1,51), (2,51), (3,51), (6,51), (103,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order2772 : HasMH 128 2772 :=
  construct words206_487 words487_206 cert_words206_487 cert_words487_206 (by decide +kernel)

private def words359_424 : Fin 4 → ℕ :=
  ![0x1, 0x106142d13300cf7530e1b4541e4ef2a625b40bd539b71263542fd25b9ab08d87d5d278f3510cff3374bd79f7e, 0x106142d13300cf7530e1b4541e4ef2a625b40bd539b71263542fd25b9ab08d87d5d278f3510cff3374bd79f7e, 0x7ef9ebd2eccff308acf1e4babe1b10d59da4bf42ac648ed9cabd02da4654f72782a2d870caef300cc8b4286081]

private theorem cert_words359_424 : valid 359 424 words359_424 :=
  valid_of_cover 359 424 words359_424 2 180 [(1,179), (7,179)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cert_words424_103_359 : valid 424 359 words424_103 := by
  intro s hs
  have h := cert_words424_103 s hs
  change ((∑ k, HadamardMaskCheck.autocorr 424 (words424_103 k) s) + 4*359) % 128 = 0
  omega

theorem order3132 : HasMH 128 3132 :=
  construct words424_103 words359_424 cert_words424_103_359 cert_words359_424 (by decide +kernel)

private def words491_428 : Fin 4 → ℕ :=
  ![0x1, 0x0, 0x23a037aeb081265334ee2bf9a3c6d9a0a0ce4707a335402d62e15ad2093823be36fb4a578b94bfd533a1f1d8cfafa649c3a602b88d3359b7ef28a13fa3a, 0x23a037aeb081265334ee2bf9a3c6d9a0a0ce4707a335402d62e15ad2093823be36fb4a578b94bfd533a1f1d8cfafa649c3a602b88d3359b7ef28a13fa3a]

private theorem cert_words491_428 : valid 491 428 words491_428 :=
  valid_of_cover 491 428 words491_428 4 123 [(1,245), (2,245)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words428_491 : Fin 4 → ℕ :=
  ![0xefeeffffeeeeeefeffefffefefefeeffeeeeefeeeefeffeeeffeeffeefffeefeffffefffffeeffefefefeeefeefeffffffeeeeffeff, 0xfeffeeeeffffffefeefeeefefefeffeefffffeffffefeefffeeffeeffeeeffefeeeefeeeeeffeefefefefffeffefeeeeeeffffeefee, 0x11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe]

private theorem cert_words428_491 : valid 428 491 words428_491 :=
  valid_of_cover 428 491 words428_491 3 143 [(1,106), (2,53), (4,53), (5,106), (8,53), (10,53), (107,2), (214,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order3676 : HasMH 128 3676 :=
  construct words428_491 words491_428 cert_words428_491 cert_words491_428 (by decide +kernel)

private def words743_206 : Fin 4 → ℕ :=
  ![0x1, 0x5274c2e21a419bd184789610292dea607c1257ad5837d57444c8359b3fc8d38547aa0070c363b8df672d15b7ba3333a212574b1904e2393cf1ffaa1d5e34ec032653ecddd15413e54a15b7c1f9a84b6bf796e1de74267da7b8bcd1b5e, 0x0, 0x5274c2e21a419bd184789610292dea607c1257ad5837d57444c8359b3fc8d38547aa0070c363b8df672d15b7ba3333a212574b1904e2393cf1ffaa1d5e34ec032653ecddd15413e54a15b7c1f9a84b6bf796e1de74267da7b8bcd1b5e]

private theorem cert_words743_206 : valid 743 206 words743_206 :=
  valid_of_cover 743 206 words743_206 2 372 [(1,371), (5,371)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cert_words206_487_743 : valid 206 743 words206_487 := by
  intro s hs
  have h := cert_words206_487 s hs
  change ((∑ k, HadamardMaskCheck.autocorr 206 (words206_487 k) s) + 4*743) % 128 = 0
  omega

theorem order3796 : HasMH 128 3796 :=
  construct words206_487 words743_206 cert_words206_487_743 cert_words743_206 (by decide +kernel)

private def words431_586 : Fin 4 → ℕ :=
  ![0x1, 0x1064429353118835b671e4607d1c40b76cf287a43a9247d517ab712a17541db6a3da1eb0c912fdc741f9d8719253ee773536bdd9f7e, 0x0, 0x1064429353118835b671e4607d1c40b76cf287a43a9247d517ab712a17541db6a3da1eb0c912fdc741f9d8719253ee773536bdd9f7e]

private theorem cert_words431_586 : valid 431 586 words431_586 :=
  valid_of_cover 431 586 words431_586 5 345 [(1,215), (7,215)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words586_431 : Fin 4 → ℕ :=
  ![0x575d7758f5931574d901dd1754804354545e56541b55050759d7d455477d493f54ec7055729dd5545555515d7755146570f5541517557536b4594d7551dd1773371ff151d705434457, 0x531c3708f4921564c801cd1654800250404e56540b4105025993c455477c493f50ec70405298d1105544115d3751146470a5041403517132b058082151cd1622331fe041d205434453, 0x1fb18222da0c6c125cc5cae46b5d53e09410f0f7d6f8354529d8ac5cc5b7c9cfa4bbbe7206fd8c1116d0636092e62e57235aea9f04a08787beb7c1aa294ec562e62dbe4e7d25ddf3902, 0x55555550551115545101551554004154545454541155050551555455455541155444505550155554555551555555144550555415155555141451455551551551151551515505414455]

private theorem cert_words586_431 : valid 586 431 words586_431 :=
  valid_of_cover 586 431 words586_431 17 69 [(1,73), (2,73), (3,73), (4,73), (8,73), (9,73), (11,73), (16,73), (293,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order4068 : HasMH 128 4068 :=
  construct words586_431 words431_586 cert_words586_431 cert_words431_586 (by decide +kernel)

private def words967_142 : Fin 4 → ℕ :=
  ![0x172e19bc46d79ba1303da66e82de8d060a011ab3993d69a99409f6fc90e3147c05cd400613c9de4b96865be23896d887976155d7fb38fab1d750a95b17256af51472a0e320145579161ee496e3b8259e962d846c379ffd4c5fc1d738f6c0906fd66a69436632a77faf9f4e84be899a43f37a26149dc2678b16, 0x1, 0x1, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe]

private theorem cert_words967_142 : valid 967 142 words967_142 :=
  valid_of_cover 967 142 words967_142 2 484 [(1,483), (3,483)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words142_967 : Fin 4 → ℕ :=
  ![0x155555555555555555d55555555555555555, 0x2aaaaaaaaaaaaaaaaa2aaaaaaaaaaaaaaaaa, 0x2aaaaaaaaaaaaaaaaa2aaaaaaaaaaaaaaaaa, 0x15df77d5fdf5dfdfffd557577d757f5dd77f]

private theorem cert_words142_967 : valid 142 967 words142_967 :=
  valid_of_cover 142 967 words142_967 3 95 [(1,35), (2,35), (7,35), (14,35), (71,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order4436 : HasMH 128 4436 :=
  construct words142_967 words967_142 cert_words142_967 cert_words967_142 (by decide +kernel)

private def words719_424 : Fin 4 → ℕ :=
  ![0x1, 0x1, 0x1, 0x7fefacff9da4eabfc2b2d934a9d9ceeea148df18b3c34f759892f2c2f0a8fcecdd0265d0e7aa4794de1eb10b20fb2f728784d61daa18f459bf44c8c0eaf0bcb0b6e6510d3c32e704ed7a888c646ad364b2bc02a8da4600ca0801]

private theorem cert_words719_424 : valid 719 424 words719_424 :=
  valid_of_cover 719 424 words719_424 2 360 [(1,359), (11,359)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words424_719 : Fin 4 → ℕ :=
  ![0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, 0x1010101010101010001010001000001010101010101000101010001010101010101000101010101000100010000010001010100, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, 0x1000001000000010001000000010000010101000000010000000000010100000000000000000000000000000001010001]

private theorem cert_words424_719 : valid 424 719 words424_719 :=
  valid_of_cover 424 719 words424_719 15 311 [(1,26), (2,26), (3,26), (4,13), (5,26), (6,26), (7,26), (8,13), (10,26), (11,26), (12,13), (13,26), (14,26), (16,13), (20,13), (23,26), (28,13), (31,26), (32,13), (40,13), (53,2), (106,2), (159,2), (212,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order4572 : HasMH 128 4572 :=
  construct words424_719 words719_424 cert_words424_719 cert_words719_424 (by decide +kernel)

private def words983_258 : Fin 4 → ℕ :=
  ![0x1, 0x1, 0x4354a26718c182c2b4691b157c45da509ca247c82029f42273ef53037b3cd6644c3f49c19713fb49519145986aa251d093e1ff8be730a055a7bdb4be1b2782d2421a55faf3182e007836f475baa9e65d76756d2037167c6d03cdd994c3213f350831bbd06bfbec1dbac6f5a45dc1572769d2bcbe7ce719bad53de, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe]

private theorem cert_words983_258 : valid 983 258 words983_258 :=
  valid_of_cover 983 258 words983_258 2 492 [(1,491), (5,491)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words258_983 : Fin 4 → ℕ :=
  ![0x1041041041041041041041041041041241041041041041041041041041041041, 0x200a20a08828a20808008800a28a00208208a00000a20228220800820200800a0, 0x347be7b4d965b6794d14f9c5bedbc734f3cdb47147b653ef3e59c71e73c5945bc, 0x280a20a8a8aaaa088a088802a2aa0028820aa80080aa2228222800820202882a0]

private theorem cert_words258_983 : valid 258 983 words258_983 :=
  valid_of_cover 258 983 words258_983 17 167 [(1,42), (2,42), (3,21), (4,42), (5,42), (6,21), (9,21), (12,21), (43,2), (86,2), (129,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order4964 : HasMH 128 4964 :=
  construct words258_983 words983_258 cert_words258_983 cert_words983_258 (by decide +kernel)

private def words79_1166 : Fin 4 → ℕ :=
  ![0x130b409e755186fd2f36, 0x130b409e755186fd2f36, 0x130b409e755186fd2f36, 0x7ffffffffffffffffffe]

private theorem cert_words79_1166 : valid 79 1166 words79_1166 :=
  valid_of_cover 79 1166 words79_1166 2 40 [(1,39), (3,39)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words1166_79 : Fin 4 → ℕ :=
  ![0x8000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000000000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800, 0x3ff7fffffffffffffffdfffff7ffffdfffff7ffffdfffff7fffffffffffffffffffff7ffffffffff7fffffffffffffffffffff7fffffffffffffffdffffffffffdfffff7fffffffffffffffffffff7ffffdffffffffffdffffffffffffffff7fffffffffffffffffffff7ffffffffff7fffffffffffffffffffff7ffffdfffff7ffffdfffff7ffffdffffffffffffffff7ff, 0x8000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000000000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800, 0x40000100000000001000000000000000040000000000000000000004000000000040000000000000000000004000010000040000100000400001000000000000000040000100000000000000004000010000040000100000400001000000000000000000000100000000001000000000000000000000100000000000000004000000000040000100000000001]

private theorem cert_words1166_79 : valid 1166 79 words1166_79 :=
  valid_of_cover 1166 79 words1166_79 7 833 [(1,130), (2,130), (3,130), (4,130), (5,130), (6,130), (8,130), (9,130), (11,26), (22,26), (33,26), (44,26), (53,10), (106,10), (583,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order4980 : HasMH 128 4980 :=
  construct words1166_79 words79_1166 cert_words1166_79 cert_words79_1166 (by decide +kernel)

private theorem cert_words156_279_1143 : valid 156 1143 words156_279 := by
  intro s hs
  have h := cert_words156_279 s hs
  change ((∑ k, HadamardMaskCheck.autocorr 156 (words156_279 k) s) + 4*1143) % 128 = 0
  omega

private def slices1143 (k : Fin 4) (x : Fin 3 × Fin 3) : ℕ :=
  ![![![0x7ffffffffffffffffffffffffffffffe, 0x7fffffffffffffffffffffffffffffff, 0x7fffffffffffffffffffffffffffffff], ![0x7fffffffffffffffffffffffffffffff, 0x0, 0x0], ![0x7fffffffffffffffffffffffffffffff, 0x0, 0x0]], ![![0x1, 0x7ffffffffffffffffffffffffffffffe, 0x7ffffffffffffffffffffffffffffffe], ![0x7ffffffffffffffffffffffffffffffe, 0x0, 0x0], ![0x7ffffffffffffffffffffffffffffffe, 0x0, 0x0]], ![![0x7fffffffffffffffffffffffffffffff, 0x1, 0x1], ![0x1, 0x7ffffffffffffffffffffffffffffffe, 0x7ffffffffffffffffffffffffffffffe], ![0x1, 0x7ffffffffffffffffffffffffffffffe, 0x7ffffffffffffffffffffffffffffffe]], ![![0x1, 0x0, 0x0], ![0x0, 0x7ffffffffffffffffffffffffffffffe, 0x7ffffffffffffffffffffffffffffffe], ![0x0, 0x7ffffffffffffffffffffffffffffffe, 0x7ffffffffffffffffffffffffffffffe]]] k x.1 x.2

private theorem corr1143 : HadamardJoinedArrays.compensates (fun k => HadamardProductMasks.signs (m:=128) (n:=127) (slices1143 k)) 156 :=
  HadamardMod128ProductJoined.check_slices slices1143 3 85 [(1,126)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order5196 : HasMH 128 5196 :=
  construct_with_right_cyclic (fun k => HadamardProductMasks.signs (m:=128) (n:=127) (slices1143 k)) words156_279 ![3, 5, 1, 5]
    (by simp) (fun k => HadamardProductMasks.isSign (slices1143 k)) corr1143 cert_words156_279_1143
    (by simp_rw [HadamardProductMasks.sum_eq]; decide +kernel) (by decide +kernel)

private def words727_598 : Fin 4 → ℕ :=
  ![0x0, 0x16381e9517ec9232463fbce092181a0c646d1fab8eb0a915c35807d1069915b43c617db712abddde91adda119d964677a44a7684442ab7124179c3d257669f741fe53c576af28e2a0749d9cfa7e7b6f8c2039db3b6c8175687e396, 0x16381e9517ec9232463fbce092181a0c646d1fab8eb0a915c35807d1069915b43c617db712abddde91adda119d964677a44a7684442ab7124179c3d257669f741fe53c576af28e2a0749d9cfa7e7b6f8c2039db3b6c8175687e396, 0x1]

private theorem cert_words727_598 : valid 727 598 words727_598 :=
  valid_of_cover 727 598 words727_598 7 104 [(1,363), (3,363)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words598_727 : Fin 4 → ℕ :=
  ![0x200000080000000000000000002000000000000200000000000000000000000000000000000000200000080000020000008000000000000800000000000080000020000000000000000, 0x200000080000020000008000002000000800000200000080000020000008000002000000000000200000080000020000008000002000000800000200000080000020000008000002000, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x1000000000000100000000000000000004000001000000000000000000040000010000000000001000000000000100000040000010000004000001]

private theorem cert_words598_727 : valid 598 727 words598_727 :=
  valid_of_cover 598 727 words598_727 41 423 [(1,132), (2,132), (5,132), (10,132), (13,11), (23,12), (26,11), (46,12), (65,11), (130,11), (299,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order5300 : HasMH 128 5300 :=
  construct words598_727 words727_598 cert_words598_727 cert_words727_598 (by decide +kernel)

private def words71_1420 : Fin 4 → ℕ :=
  ![0x0, 0x0, 0x1, 0x7ee9b8d68e94e26881]

private theorem cert_words71_1420 : valid 71 1420 words71_1420 :=
  valid_of_cover 71 1420 words71_1420 2 36 [(1,35), (7,35)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words1420_71 : Fin 4 → ℕ :=
  ![0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001, 0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001, 0xffffffffffffffffffffffffffffffffffefffffffffffffffffffefffffffffeffffeffffffffffffffefffffffffffffffffffeffffeffffeffffffffffffffefffffffffeffffffffffffffefffffffffeffffeffffefffffffffffffffffffefffffffffeffffefffffffffefffffffffeffffefffffffffffffffffffeffffeffffefffffffffeffffeffffffffffffffefffffffffeffffeffffefffffffffeffffeffffeffffeffffeffffeffffe, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe]

private theorem cert_words1420_71 : valid 1420 71 words1420_71 :=
  valid_of_cover 1420 71 words1420_71 3 947 [(1,140), (2,140), (4,140), (5,70), (7,140), (10,35), (11,140), (14,140), (19,140), (20,35), (28,140), (35,70), (70,35), (71,4), (140,35), (142,4), (284,4), (355,2), (710,1), (781,4)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order5964 : HasMH 128 5964 :=
  construct words1420_71 words71_1420 cert_words1420_71 cert_words71_1420 (by decide +kernel)

private def words211_1284 : Fin 4 → ℕ :=
  ![0x1, 0x1, 0x31a9633dd3e0a04d18b406fa62ab9a09fd2e74dfaf83443396a72, 0x0]

private theorem cert_words211_1284 : valid 211 1284 words211_1284 :=
  valid_of_cover 211 1284 words211_1284 4 53 [(1,105), (2,105)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words1284_211 : Fin 4 → ℕ :=
  ![0xb0ed23acebd2999d0932bed13ca61ea4459e7a6330a11654da1797c3e48bb3ff4f662421caab41f2c87f91467ce9dcc7840956680e5a0fc22bcfad3898c0822afd02cb71fb4549f6a7231b10755ca0696d3f58aa3ee4e763520daba40e2d97e81577df9cdc6941857781f5b1fd32adfbc3988d1833aec03db60fa5558f7b7321a00645db0786c2f49ab2ef5e673430cbbb50f3d86e90566de8ccd6851947691e4, 0x4a00844204244260a6c84026c268a04a2820800c864a68a20068240808244800a08848860044a60824804a28820220204a64a08260b4c02c84004086422c24c000a4020c048a2400484ca4ca08a24a0482c02404c00800882ca24048a0ca6806ca08204220868a68804a0906024c02002c26426484402c824860028a6084884c06c82824c86c240a6404002080ca4c24402c04820026880006022822c22886c03, 0xfbfdb6fffff7dbedbefbeff6ffffbfff7dbffb7fb7fb6ff7db6fb6dbfdbefbeffeff7db6dbfff6fbfdfedb7ffffbedf6df7df7fb7fffdfffbedffdbfdbfdb7fbedb7db6dfedf7df7ff7fbedb6dfffb7dfeff6dbffffdf6fb6fbefbfdbfffefffdf6ffedfedfedbfdf6dbedb6ff6fbefbffbfdf6db6fffdbeff7fb6dffffefb7db7df7dfedffff7ffefb7ff6ff6ff6dfefb6df6db7fb7df7dffdfefb6db7ffedf6, 0x7f83dd77877c77f3fffdd37ff7cbf87fab78b58fde7ffbfa35fb793d8b7d7d93f9bdcbdf35c7ff3d27d97fabda37b3797fe7f8b7e3ecf5afdd35c3de77af7cf593fc359f5dbfa7587dcffdff9bfa7f879bf5b75cf58b59bdbffb75cbf8f7fb5eff9b7977b3dfbfebd97f9a5f37df5b35af7e77f7dd75afdb5de35bbfe3ddbdcf5efdab7dfdeb7c3ff75c35b3d9ffdf7d75bf5d37837ebd835e37bb7bf7abdff5b]

private theorem cert_words1284_211 : valid 1284 211 words1284_211 :=
  valid_of_cover 1284 211 words1284_211 11 467 [(1,106), (2,106), (3,106), (4,106), (5,106), (6,53), (8,106), (10,106), (12,53), (15,106), (19,106), (24,53), (30,53), (59,106), (107,2), (214,2), (321,2), (428,2), (535,2), (642,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order5980 : HasMH 128 5980 :=
  construct words1284_211 words211_1284 cert_words1284_211 cert_words211_1284 (by decide +kernel)

private def words1103_424 : Fin 4 → ℕ :=
  ![0x1, 0x1, 0x1, 0x7ac8e1d4bc53f724def4731beb6b0870e6fdbb753f4a038bf9cb78da45c03b50ac29eab6df8a2f360aae249c515ac49bbf93f09e7bc5e2cc6477e1050acf665488b04986ecc89e6df2eed5990caf5f7811d9ccb85c2186f0360226dca575c6db8aaf930bae0492a86bcaf523fc5da4e12c602e3fad0351224098f1ef29282731d084db1035c2d478eca1]

private theorem cert_words1103_424 : valid 1103 424 words1103_424 :=
  valid_of_cover 1103 424 words1103_424 3 368 [(1,551), (5,551)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cert_words424_719_1103 : valid 424 1103 words424_719 := by
  intro s hs
  have h := cert_words424_719 s hs
  change ((∑ k, HadamardMaskCheck.autocorr 424 (words424_719 k) s) + 4*1103) % 128 = 0
  omega

theorem order6108 : HasMH 128 6108 :=
  construct words424_719 words1103_424 cert_words424_719_1103 cert_words1103_424 (by decide +kernel)

private def words1483_110 : Fin 4 → ℕ :=
  ![0x349a3c32b15eb0a274bc8d4675bb32a684cf711f3f1cdfd6c1883430b4b777c62acb5e0585acf855b100fc1b5d1548861af82f2bf08be5ab619b249190800a92a6360e30c907be9c2bcd331e417f989825fdbbaf510abd719c09e8989a6e6e86fc67142af750a22405be6e6017d87334c2bc6821f6cf38f939ab6affef676db26792a582ef02b0be0a79eed574527c0ff7255e0ca5e5f852cab9c1112d2f3d3ee7c9404c70307710cde9ab322519d4ec2d1baf28572b3c3a6d2, 0x349a3c32b15eb0a274bc8d4675bb32a684cf711f3f1cdfd6c1883430b4b777c62acb5e0585acf855b100fc1b5d1548861af82f2bf08be5ab619b249190800a92a6360e30c907be9c2bcd331e417f989825fdbbaf510abd719c09e8989a6e6e86fc67142af750a22405be6e6017d87334c2bc6821f6cf38f939ab6affef676db26792a582ef02b0be0a79eed574527c0ff7255e0ca5e5f852cab9c1112d2f3d3ee7c9404c70307710cde9ab322519d4ec2d1baf28572b3c3a6d2, 0x349a3c32b15eb0a274bc8d4675bb32a684cf711f3f1cdfd6c1883430b4b777c62acb5e0585acf855b100fc1b5d1548861af82f2bf08be5ab619b249190800a92a6360e30c907be9c2bcd331e417f989825fdbbaf510abd719c09e8989a6e6e86fc67142af750a22405be6e6017d87334c2bc6821f6cf38f939ab6affef676db26792a582ef02b0be0a79eed574527c0ff7255e0ca5e5f852cab9c1112d2f3d3ee7c9404c70307710cde9ab322519d4ec2d1baf28572b3c3a6d2, 0x0]

private theorem cert_words1483_110 : valid 1483 110 words1483_110 :=
  valid_of_cover 1483 110 words1483_110 4 371 [(1,741), (2,741)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words110_1483 : Fin 4 → ℕ :=
  ![0x3ff7faffd7fbff7bcefdbdbf73de, 0x2e3dc1b9b756f2585a8b317e29c4, 0x3def7bdef7bdeffbdef7bdef7bdf, 0x3fe7fafed7bbef7bcefdbdaf73de]

private theorem cert_words110_1483 : valid 110 1483 words110_1483 :=
  valid_of_cover 110 1483 words110_1483 3 37 [(1,20), (2,20), (4,20), (5,5), (7,20), (10,5), (11,4), (20,5), (22,4), (35,5), (55,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order6372 : HasMH 128 6372 :=
  construct words110_1483 words1483_110 cert_words110_1483 cert_words1483_110 (by decide +kernel)

private def words1367_258 : Fin 4 → ℕ :=
  ![0x1, 0x1, 0x5374e2a65ed18892962a8a3139594960dd66958c985880f061ad7738620873c41e6b67c2dd66681f597c573c08055ea453916ddf37a3b1e85395c40952e0fe42107a8389a693fb40db3f36c68399157fe77d22fa1337a0bb41180157663e9c930324fd20369a6e3ea1f7bd80f8b56fdc5635e8723a1304497635da855fefc315c16507e99944bc192987dc31efb9e3114a79f0fee5e6ce569944f96d656373aeab96b6ee74859ab8d135e, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe]

private theorem cert_words1367_258 : valid 1367 258 words1367_258 :=
  valid_of_cover 1367 258 words1367_258 2 684 [(1,683), (5,683)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cert_words258_983_1367 : valid 258 1367 words258_983 := by
  intro s hs
  have h := cert_words258_983 s hs
  change ((∑ k, HadamardMaskCheck.autocorr 258 (words258_983 k) s) + 4*1367) % 128 = 0
  omega

theorem order6500 : HasMH 128 6500 :=
  construct words258_983 words1367_258 cert_words258_983_1367 cert_words1367_258 (by decide +kernel)

private def words1447_206 : Fin 4 → ℕ :=
  ![0x16280c9451e593647753bc67821f38256a3a371f9aa4786e841803ab1f801c322dcc4ac91f6b16fb82d8d8312f916cf9c46146d0111e998a13bb840117b55f595ca6a4a535ccf49616ea3d9f177dbacbd11de3d1f2940a5249bf96026db5afd6b0743847742ca241170643a89796d0cc535ada9ac5650552177fde2237ae668777f49d79dc60c9760b73e4e4be209729076cadcc4bb3c7fe072a3fe7de89e1daa60713a3a95be307be19c23511d9365875d6cfeb96, 0x1, 0x0, 0x16280c9451e593647753bc67821f38256a3a371f9aa4786e841803ab1f801c322dcc4ac91f6b16fb82d8d8312f916cf9c46146d0111e998a13bb840117b55f595ca6a4a535ccf49616ea3d9f177dbacbd11de3d1f2940a5249bf96026db5afd6b0743847742ca241170643a89796d0cc535ada9ac5650552177fde2237ae668777f49d79dc60c9760b73e4e4be209729076cadcc4bb3c7fe072a3fe7de89e1daa60713a3a95be307be19c23511d9365875d6cfeb96]

private theorem cert_words1447_206 : valid 1447 206 words1447_206 :=
  valid_of_cover 1447 206 words1447_206 2 724 [(1,723), (3,723)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words206_1447 : Fin 4 → ℕ :=
  ![0x3eebfabfffabbefefeeebaaebeebeffbeeeaeaebbfaaabfabeea, 0x15555555555555555555555555d5555555555555555555555555, 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x3eebfabfffabbefefeeebaaebeebeffbeeeaeaebbfaaabfabeea]

private theorem cert_words206_1447 : valid 206 1447 words206_1447 :=
  valid_of_cover 206 1447 words206_1447 7 59 [(1,51), (2,51), (3,51), (6,51), (103,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order6612 : HasMH 128 6612 :=
  construct words206_1447 words1447_206 cert_words206_1447 cert_words1447_206 (by decide +kernel)

private def words599_1090 : Fin 4 → ℕ :=
  ![0x1, 0x1, 0x112070d503a01b726410bdc5456db2a5c696416058fe3b567216339a68f488876b17dc33d71433c417291eeed0e9a63397b1952380e5f97d969c5ab2495d5c42f7d9b127fa3f54f1fb77e, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe]

private theorem cert_words599_1090 : valid 599 1090 words599_1090 :=
  valid_of_cover 599 1090 words599_1090 2 300 [(1,299), (7,299)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words1090_599 : Fin 4 → ℕ :=
  ![0x20080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008000080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020, 0x3dff7fdff7fdfffffff7ffffffdffffdff7fdff7ffff7fffffffff7fdffffdffffffffffffffdff7fffffffff7fdff7ffffffdff7ffff7fdffffdffffdfffffffffdfffffffffdfffffffffdffffdffffdff7ffff7fdfffffff7fdff7fffffffff7fdffffffffffffffdffffdff7fffffffff7ffff7fdff7fdffffdfffffff7ffffffdff7fdff7fdf, 0x8020000200800008000000000002000020080200000008000080200802008000000200802000000000200800000020000000800008000080200800008000080000802008000080000800000020000000802000000000200802000000080200802008000080000002008020000200000000000080000802000020080000000000000, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe]

private theorem cert_words1090_599 : valid 1090 599 words1090_599 :=
  valid_of_cover 1090 599 words1090_599 83 197 [(1,108), (2,108), (3,108), (4,108), (5,54), (6,108), (10,54), (11,108), (12,108), (13,108), (20,54), (55,54), (109,4), (218,4), (545,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order6756 : HasMH 128 6756 :=
  construct words1090_599 words599_1090 cert_words1090_599 cert_words599_1090 (by decide +kernel)

private def words487_1236 : Fin 4 → ℕ :=
  ![0x0, 0x173e4bb8249f8ad1083183af94cce61614805f53940f99aa9375f4f1bd6917694270d05136aa660fd63505fed79798ccd60a3e73ef74ae06dbe22d8316, 0x1, 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]

private theorem cert_words487_1236 : valid 487 1236 words487_1236 :=
  valid_of_cover 487 1236 words487_1236 2 244 [(1,243), (3,243)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words1236_487 : Fin 4 → ℕ :=
  ![0x0, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, 0xffffffffefffffeffefffffffffffeffeffefffffffffffffffffffffffeffeffefffffeffffffffefffffffffffefffffffffffefffffefffffeffefffffeffeffeffefffffeffeffffffffefffffeffeffffffffeffffffffffffffeffffffffefffffefffffeffeffefffffeffeffefffffeffefffffefffffffffffeffeffeffeffeffeffefffffffffffeffeffeffffffffefffffeffefff, 0x1001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001]

private theorem cert_words1236_487 : valid 1236 487 words1236_487 :=
  valid_of_cover 1236 487 words1236_487 59 419 [(1,102), (2,102), (3,102), (4,102), (5,102), (6,51), (7,102), (9,102), (10,102), (11,102), (12,51), (18,51), (20,102), (36,51), (103,2), (206,2), (309,2), (412,2), (515,2), (618,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order6892 : HasMH 128 6892 :=
  construct words1236_487 words487_1236 cert_words1236_487 cert_words487_1236 (by decide +kernel)

private def words1607_142 : Fin 4 → ℕ :=
  ![0x5371e2e43bd08ed210a9fa25080bda659160598d2bf8d5d260484448ae28c7d76c71229157283c4b6198fffc4a633b35c785564c1216525d5c9fc18d1f43be37b2ca53b46584d8603276a0c855ba0359a7c17d280befabbb031cd394b1fcf1f72f16b9133762970b1070c072d634c73f222a082feb417c1a653fa255ecfa91b3f9e4de59d235acb213823d074e7c06c545b597b7cd955e1c532339adc000e6792dc3eb1576bb71c9141ceb8aedddedf9b454e02b4e65f97659a42fef5ba06af7b48ef423d8b87135e, 0x1, 0x1, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe]

private theorem cert_words1607_142 : valid 1607 142 words1607_142 :=
  valid_of_cover 1607 142 words1607_142 2 804 [(1,803), (5,803)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cert_words142_967_1607 : valid 142 1607 words142_967 := by
  intro s hs
  have h := cert_words142_967 s hs
  change ((∑ k, HadamardMaskCheck.autocorr 142 (words142_967 k) s) + 4*1607) % 128 = 0
  omega

theorem order6996 : HasMH 128 6996 :=
  construct words142_967 words1607_142 cert_words142_967_1607 cert_words1607_142 (by decide +kernel)

private def words1579_172 : Fin 4 → ℕ :=
  ![0x31ad2218f2b3b87f44b621e4213fc5109f8b3583e7a9168be6f8a5550e9db9fb79056a75b5d97bf00680636ca8923b645682107a6388989cea536d4960785035d538bf8cc676c58824c81d68816410eefbc72eeb93f0d61a363a38b7a16197ca8c832ab3eceac16797a12e3a393a794f036288b1c2088f7d97ee947ecdbee5c919cce02e35453f5e1f96d4935a8c6e6ee39a1f7be95d923b6eac939fe9ff021645251a95f612062468f555ae0982e976a183e532e06f75c037bd87b92dd01e232b0e7bb4a72, 0x1, 0x0, 0x31ad2218f2b3b87f44b621e4213fc5109f8b3583e7a9168be6f8a5550e9db9fb79056a75b5d97bf00680636ca8923b645682107a6388989cea536d4960785035d538bf8cc676c58824c81d68816410eefbc72eeb93f0d61a363a38b7a16197ca8c832ab3eceac16797a12e3a393a794f036288b1c2088f7d97ee947ecdbee5c919cce02e35453f5e1f96d4935a8c6e6ee39a1f7be95d923b6eac939fe9ff021645251a95f612062468f555ae0982e976a183e532e06f75c037bd87b92dd01e232b0e7bb4a72]

private theorem cert_words1579_172 : valid 1579 172 words1579_172 :=
  valid_of_cover 1579 172 words1579_172 5 316 [(1,789), (2,789)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words172_1579 : Fin 4 → ℕ :=
  ![0x1111111111111111111111111111111111111111111, 0x85fe9a9324a38ce06157a742af3f19c7db66d4d00bc, 0xfeefefeefffefffffeeefefffeeeeefeeeffefeffee, 0x1111111111111111111111111111111111111111111]

private theorem cert_words172_1579 : valid 172 1579 words172_1579 :=
  valid_of_cover 172 1579 words172_1579 15 23 [(1,42), (2,21), (3,42), (4,21), (6,21), (8,21), (43,2), (86,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order7004 : HasMH 128 7004 :=
  construct words172_1579 words1579_172 cert_words172_1579 cert_words1579_172 (by decide +kernel)

private def words479_1298 : Fin 4 → ℕ :=
  ![0x0, 0x4502527511c72582b371706a16f1966854cdf0a3a527b117cc9433cbf02c33d6cc17721b5a3af04cd5e9967097a9f17132be5b1c7751b5bf5dffe, 0x4502527511c72582b371706a16f1966854cdf0a3a527b117cc9433cbf02c33d6cc17721b5a3af04cd5e9967097a9f17132be5b1c7751b5bf5dffe, 0x1]

private theorem cert_words479_1298 : valid 479 1298 words479_1298 :=
  valid_of_cover 479 1298 words479_1298 2 240 [(1,239), (13,239)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words1298_479 : Fin 4 → ℕ :=
  ![0x2ea4ef3e0c236a2dd49de7c1846d44ba93bcf8308da8b752779f0611b512ea4ef3e0c236a2dd49de7c1846d44ba93bcf8308da8b752779f0611b512ea4ef3e0c236a2dd49de7c1846d44ba93bcf8308da8b752779f0611b512ea4ef3e0c236a2dd49de7c1846d44ba93bcf8308da8b752779f0611b512ea4ef3e0c236a2dd49de7c1846d44ba93bcf8308da8b752779f0611b512ea4ef3e0c236a2dd49de7c1846d44, 0x2aaaabaaaaaeaaa2baaaaaeaaaabaaaaaeaaaabaaaaacaaaabaaaaaeaaaabaaaaaeaaaabaa2aaeaaaabaaaaaeaaaabaaaaaeaaa8baaaaaeaaaabaaaaaeaaaabaaaaae2aaabaaaaaeaaaabaaaaaeaaaabaa8aaeaaaabaaaaaeaaaabaaaaaeaaaa3aaaaaeaaaabaaaaaeaaaabaaaaae8aaabaaaaaeaaaabaaaaaeaaaabaaa2aeaaaabaaaaaeaaaabaaaaaeaaaa9aaaaaeaaaabaaaaaeaaaabaaaaaea2aabaaaaaeaaaaa, 0x3ff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffffffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ff, 0x3ff7ffffdfffff7ffffdfffff7fffefffffffffffdfffff7ffffdfffff7bfffffffff7ffffdfffff7fffffffefffffffdffffffffffffffff7ffffbfffff7ffffffffff7ffffdfffff7efffffffff7fffffffffffffffdfffbfffffffffffffffffdffffffffffcffffffffffdfffff7ffffffffff7fbffdfffffffffffffffffffffdfffefffffffffffffffffffffff7ffffdbffffffffffffffffffffffffffffe]

private theorem cert_words1298_479 : valid 1298 479 words1298_479 :=
  valid_of_cover 1298 479 words1298_479 7 371 [(1,290), (2,290), (4,290), (11,29), (13,290), (22,29), (44,29), (59,10), (118,10), (121,29), (649,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order7108 : HasMH 128 7108 :=
  construct words1298_479 words479_1298 cert_words1298_479 cert_words479_1298 (by decide +kernel)

private def words971_814 : Fin 4 → ℕ :=
  ![0x22b220a7e2fa239013e70126b6a468bbe8f14694bea8f69325d667da936f6034062b15a98fc7288e2103723a118768f5f29c1996c685192368a0c70083eff1cfae93b675e9c9667c6b050e91e77a3b13f7b8eeb1c0e6a572b9fd3f90936a419945b3690ea82d69d70e822e9da929b7f1837f63ba0b81afbb2ba, 0x22b220a7e2fa239013e70126b6a468bbe8f14694bea8f69325d667da936f6034062b15a98fc7288e2103723a118768f5f29c1996c685192368a0c70083eff1cfae93b675e9c9667c6b050e91e77a3b13f7b8eeb1c0e6a572b9fd3f90936a419945b3690ea82d69d70e822e9da929b7f1837f63ba0b81afbb2ba, 0x22b220a7e2fa239013e70126b6a468bbe8f14694bea8f69325d667da936f6034062b15a98fc7288e2103723a118768f5f29c1996c685192368a0c70083eff1cfae93b675e9c9667c6b050e91e77a3b13f7b8eeb1c0e6a572b9fd3f90936a419945b3690ea82d69d70e822e9da929b7f1837f63ba0b81afbb2ba, 0x0]

private theorem cert_words971_814 : valid 971 814 words971_814 :=
  valid_of_cover 971 814 words971_814 3 324 [(1,485), (2,485)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words814_971 : Fin 4 → ℕ :=
  ![0x3ff7feffdffbff7feffdffbff7feffdffbff7beffdffbff7feffdffbff7feffdf7bff7feffdffbff7feffdffbff7feffdffbff7feffdffbbf7feffdfdbff7feffcffbff7feffdffbff7faffdffbff5feffdffbff7feffdff3ff7feffdbfbff7fefddffbff7fe, 0x2e2dc5b8b716e2dc5b9b716e2dc5b8b716e2d85b8b716e2dc5b8b717e2dc5b8b716e2dc5b8f716e2dc5b8b716e2dd5b8b716e25c5b8b716a2dc5b8b716e2dc5b8a716e2dc5b8b716e2dc1b8b716e2dc5b8b716f2dc5b8b716e2dc5b8b316e2dc5b8b716e2dc4, 0x3ffffffffdffffffffefffffffff7ffffffffbffffffffdffffffffefffffffff7ffffffffbffffffffdffffffffeffffffffffffffffffbffffffffdffffffffefffffffff7ffffffffbffffffffdffffffffefffffffff7ffffffffbffffffffdfffffffff, 0x3ff7feffdffbff7fefedffbff7feffdffbff7beffdffbff7feffdffaff7feffdf7bff7feff9ffbff7feffdffbff7eeffdffbff7feffdffbbf7feffdfdbff7feffcffbff7feffdffbff7faffdffbff5feffdffbef7feffdff3ff7feffdbfbff7fefddffbff7fe]

private theorem cert_words814_971 : valid 814 971 words814_971 :=
  valid_of_cover 814 971 words814_971 5 163 [(1,180), (2,180), (4,180), (7,180), (11,36), (22,36), (37,5), (74,5), (148,5), (259,5), (407,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order7140 : HasMH 128 7140 :=
  construct words814_971 words971_814 cert_words814_971 cert_words971_814 (by decide +kernel)

private def words1511_334 : Fin 4 → ℕ :=
  ![0x1, 0x100304445b05303565338a50335a104a376d274f0ec4d862555f1a279c425035c91e3b39f6092e60ef54e8b124f6c0791c222777af16990c6f87a4751d77010b32b59303f94e8b5e82eb7855961ce93d00ecab2321edc5cf521d34ab7df0412ad347b50c5c487b3b2ac8ff4368c79655e128be852e8d603f3652b32f7f114751da1e09cf66970a111bbbc761fc90db72e8d508f98b6f906323876c53f5bdc61ba70555b9e4dc8f0d1b4913adf7a533f5ae335953f35f25dddf3ff7fe, 0x0, 0x100304445b05303565338a50335a104a376d274f0ec4d862555f1a279c425035c91e3b39f6092e60ef54e8b124f6c0791c222777af16990c6f87a4751d77010b32b59303f94e8b5e82eb7855961ce93d00ecab2321edc5cf521d34ab7df0412ad347b50c5c487b3b2ac8ff4368c79655e128be852e8d603f3652b32f7f114751da1e09cf66970a111bbbc761fc90db72e8d508f98b6f906323876c53f5bdc61ba70555b9e4dc8f0d1b4913adf7a533f5ae335953f35f25dddf3ff7fe]

private theorem cert_words1511_334 : valid 1511 334 words1511_334 :=
  valid_of_cover 1511 334 words1511_334 2 756 [(1,755), (11,755)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words334_1511 : Fin 4 → ℕ :=
  ![0x155555555555555555555555555555555555555555d55555555555555555555555555555555555555555, 0x3feffbeeefbefbfbfaeeaeebfeaefebffeaaebfabafbfabeffeaabeaefeabeefeefababaebaeeebaaeaa, 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x3feffbeeefbefbfbfaeeaeebfeaefebffeaaebfabafbfabeffeaabeaefeabeefeefababaebaeeebaaeaa]

private theorem cert_words334_1511 : valid 334 1511 words334_1511 :=
  valid_of_cover 334 1511 words334_1511 3 223 [(1,83), (2,83), (5,83), (10,83), (167,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order7380 : HasMH 128 7380 :=
  construct words334_1511 words1511_334 cert_words334_1511 cert_words1511_334 (by decide +kernel)

def orders : List ℕ := [1740, 2108, 2772, 3132, 3676, 3796, 4068, 4436, 4572, 4964, 4980, 5196, 5300, 5964, 5980, 6108, 6372, 6500, 6612, 6756, 6892, 6996, 7004, 7108, 7140, 7380]

theorem certified (n : ℕ) (hn : n ∈ orders) : HasMH 128 n := by
  simp only [orders, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact order1740
  · exact order2108
  · exact order2772
  · exact order3132
  · exact order3676
  · exact order3796
  · exact order4068
  · exact order4436
  · exact order4572
  · exact order4964
  · exact order4980
  · exact order5196
  · exact order5300
  · exact order5964
  · exact order5980
  · exact order6108
  · exact order6372
  · exact order6500
  · exact order6612
  · exact order6756
  · exact order6892
  · exact order6996
  · exact order7004
  · exact order7108
  · exact order7140
  · exact order7380

#print axioms certified

end HadamardMod128CensusJoined
