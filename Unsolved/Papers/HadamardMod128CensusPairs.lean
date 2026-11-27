import Unsolved.Papers.HadamardJoinedMasks

/-!
# Paired cyclic arrays replacing ordinary Hadamard inputs

These are explicit joins of two cyclic four-block arrays of total order
four times the sum of their lengths. Their row sums and autocorrelations
are checked from the sign words. The (307,18,1) and (57,8,1) difference sets are from
Daniel M. Gordon’s La Jolla Difference Set Repository
(https://github.com/dmgordo/difference-sets). Their negative positions are encoded as orbit masks.
-/

namespace HadamardMod128CensusPairs
open HadamardModular HadamardJoinedMasks
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def words39_244 : Fin 4 → ℕ :=
  ![0x4a23e7c453, 0x7ffbffdfff, 0x7ff3ffddf6, 0x1bf969522f]

private theorem cert_words39_244 : valid 39 244 words39_244 :=
  valid_of_cover 39 244 words39_244 29 35 [(1,6), (2,6), (3,3), (4,6), (6,3), (7,6), (12,3), (13,2), (21,3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words244_39 : Fin 4 → ℕ :=
  ![0xb1b11331dd9159551d1199977513d3b97915dd33311715535137719911b1b, 0x1011000111110108101100111111115111111100110102101111100011010, 0x5e1b4c01133d072a705b60111979395393d31100db41ca9c179910065b0f4, 0x44a0ce2042a08082a4066882840404042822cc04a82020a8408e60a4400]

private theorem cert_words244_39 : valid 244 39 words244_39 :=
  valid_of_cover 244 39 words244_39 23 191 [(1,20), (2,20), (3,20), (4,20), (5,20), (8,20), (10,20), (15,20), (16,20), (17,20), (25,20), (34,20), (61,2), (122,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order1132 : HasMH 128 1132 :=
  construct words39_244 words244_39 cert_words39_244 cert_words244_39 (by decide +kernel)

private def words106_211 : Fin 4 → ℕ :=
  ![0x20000000000001, 0x1d555d55ddf757d55575df55574, 0x3857dd55dcb7f3d09676ef65bf4, 0x12fd77ff761d5b7a3cdc45cf15f]

private theorem cert_words106_211 : valid 106 211 words106_211 :=
  valid_of_cover 106 211 words106_211 13 49 [(1,13), (2,13), (3,13), (4,13), (5,13), (7,13), (8,13), (10,13), (53,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words211_106 : Fin 4 → ℕ :=
  ![0x7f77dee37d1f7fb2e75ffd159d566df7b2d38bb65c7fbbdcf958c, 0x3b63dea7ff5ffed626f6dc1f1d6b8f83b6f646b7ffaffe57bc6dc, 0x4ede2d5ea2fcd96ffbeb23eefbfdf77c4d7dff69b3f457ab47b72, 0x449cb1dc8ee387fddda9fbebe6bdf2fe4fadfd49e3d8edef6ffff]

private theorem cert_words211_106 : valid 211 106 words211_106 :=
  valid_of_cover 211 106 words211_106 5 169 [(1,35), (2,35), (4,35), (8,35), (16,35), (29,35)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order1268 : HasMH 128 1268 :=
  construct words106_211 words211_106 cert_words106_211 cert_words211_106 (by decide +kernel)

private def words165_236 : Fin 4 → ℕ :=
  ![0x10842109421084218842108461084210a42108421, 0x4160084820a2040010190290092c8308001648840, 0x1be9ff7bfdf5dffffefe6fdeff7db7ef7ffe9bf7bf, 0x1b6db6db6db6db6db6db6db6db6db6db6db6db6db6]

private theorem cert_words165_236 : valid 165 236 words165_236 :=
  valid_of_cover 165 236 words165_236 38 152 [(1,20), (2,20), (3,20), (5,10), (6,20), (7,20), (10,10), (11,4), (14,20), (15,5), (30,5), (33,4), (55,2), (77,4)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words236_165 : Fin 4 → ℕ :=
  ![0xeeeeeeeeeeeeeeceeeeeeeeeeeeeeaeeeeeeeeeeeeee6eeeeeeeeeeeeee, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeef, 0xaa82ace8208ca88642668e0600a402ea4ee2e0c226a24c48ce6c0846c44]

private theorem cert_words236_165 : valid 236 165 words236_165 :=
  valid_of_cover 236 165 words236_165 3 79 [(1,58), (2,29), (4,29), (8,29), (11,58), (22,29), (59,2), (118,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order1604 : HasMH 128 1604 :=
  construct words165_236 words236_165 cert_words165_236 cert_words236_165 (by decide +kernel)

private def words248_161 : Fin 4 → ℕ :=
  ![0xfcfade6cfaf6bedaf6ee7cb6eedefa6edebcf6debe7aecbe7ef6da7efceeb6, 0x1010001000000010000010001000101000000000101010000010100010101, 0xffd7f3bdfeafe67bfe5ecef7febe9deffd7e3adefafe77bff4fcef7eebf9de, 0xd0000002a20200064404000e8808001c1010003a20200074404000e8808000]

private theorem cert_words248_161 : valid 248 161 words248_161 :=
  valid_of_cover 248 161 words248_161 35 163 [(1,10), (2,10), (3,10), (4,5), (5,10), (6,10), (7,10), (8,5), (9,10), (10,10), (11,10), (12,5), (13,10), (14,10), (15,10), (19,10), (20,5), (22,10), (24,5), (27,10), (28,5), (30,10), (31,2), (37,10), (39,10), (40,5), (44,5), (56,5), (60,5), (62,2), (88,5), (120,5), (124,1), (155,2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words161_248 : Fin 4 → ℕ :=
  ![0x14897021ca910214a83261c18506049932254397, 0x1ef7e9bfe75e7ffef4fddbe5efbfbbf6edd7afce8, 0x40000080000100000200000400000800001, 0x1eb3287d6650facca1f59943eb3287d6650facca0]

private theorem cert_words161_248 : valid 161 248 words161_248 :=
  valid_of_cover 161 248 words161_248 2 81 [(1,33), (3,33), (5,33), (7,11), (11,33), (23,3), (35,11), (69,3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order1636 : HasMH 128 1636 :=
  construct words248_161 words161_248 cert_words248_161 cert_words161_248 (by decide +kernel)

private def words140_293 : Fin 4 → ℕ :=
  ![0x2040810204081120408102050810304080, 0xeefeefeeceeffefefafeeeefff7eeffefff, 0x3f4da873f4da872f4da873f4ca873e4da87, 0x3f4da873f4da873f4da873f4da873f4da87]

private theorem cert_words140_293 : valid 140 293 words140_293 :=
  valid_of_cover 140 293 words140_293 23 67 [(1,12), (2,12), (3,12), (4,12), (5,6), (6,12), (7,4), (10,3), (11,12), (12,12), (13,12), (14,4), (15,6), (20,3), (28,4), (30,3), (35,2), (60,3), (70,1), (77,4)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words293_140 : Fin 4 → ℕ :=
  ![0x298c110450410092640046030a4001002007032a058082010cc1622221be041d205430003, 0x270e4680194800c08c00810850520934a484040481e554281221d10400191005200000ad, 0x1, 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe]

private theorem cert_words293_140 : valid 293 140 words293_140 :=
  valid_of_cover 293 140 words293_140 16 55 [(1,73), (2,73), (4,73), (8,73)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order1732 : HasMH 128 1732 :=
  construct words140_293 words293_140 cert_words140_293 cert_words293_140 (by decide +kernel)

private def words124_319 : Fin 4 → ℕ :=
  ![0xc8d2433ca287a54a761c48a7de0b806, 0xecc0c010eaa2a312e6564416fe9f990, 0xe402923cfb26074ac55f0ca6b88d086, 0xe63cbdd0ff6b4ba2ddf7a647b8ed6e9]

private theorem cert_words124_319 : valid 124 319 words124_319 :=
  valid_of_cover 124 319 words124_319 35 39 [(1,10), (2,5), (3,10), (4,5), (5,10), (6,5), (7,10), (10,5), (11,10), (12,5), (14,5), (15,10), (20,5), (22,5), (28,5), (30,5), (31,2), (44,5), (60,5), (62,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words319_124 : Fin 4 → ℕ :=
  ![0x5c4b89712e25c4989712e25c4b89712e25c4b89712e05c4b89612e25c4389712e25c4b89512e25c4, 0x130f00bb14019acb46301042c29ce59a65781f1553056149a44886b4bc77d39928266fd502bf0736, 0x5c4b89712e25c4989712e25c4b89712e25c4b89712e05c4b89612e25c4389712e25c4b89512e25c4, 0x100200400801202004008010020040080100200402801002104008018020040080100220400800]

private theorem cert_words319_124 : valid 319 124 words319_124 :=
  valid_of_cover 319 124 words319_124 4 80 [(1,70), (2,70), (3,70), (6,70), (11,14), (22,14), (29,5), (58,5)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order1772 : HasMH 128 1772 :=
  construct words124_319 words319_124 cert_words124_319 cert_words319_124 (by decide +kernel)

private def words172_307 : Fin 4 → ℕ :=
  ![0x408e85b0036820c085224c172b039558a1c64341882, 0xa9beb991b98717f6111703f3fff313f35d4fdd514d4, 0x2d4022139c249b167140a5a051dd1b2587290890479, 0x1111101110111111111111001111110111111010110]

private theorem cert_words172_307 : valid 172 307 words172_307 :=
  valid_of_cover 172 307 words172_307 11 47 [(1,14), (2,7), (3,14), (4,7), (6,7), (7,14), (8,7), (9,14), (12,7), (14,7), (18,7), (23,14), (24,7), (27,14), (28,7), (36,7), (43,2), (46,7), (54,7), (86,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words307_172 : Fin 4 → ℕ :=
  ![0x348e2f17f215b9d410f2ac9920290c9eb8fb11a7720e286cf6bfb66cab0f7d46257b0170b8ed2, 0x0, 0x1, 0x77dfffefff7f7fff7fbffffaffefffffffffffffffffefffdbfffffffbf7fffeffffffffffffc]

private theorem cert_words307_172 : valid 307 172 words307_172 :=
  by decide +kernel

private theorem order1916 : HasMH 128 1916 :=
  construct words172_307 words307_172 cert_words172_307 cert_words307_172 (by decide +kernel)

private def words168_341 : Fin 4 → ℕ :=
  ![0x2c58b962c4cb172e58b072c58a972c5cb062e48a17, 0xf4300fa8887d4d42eb621e5310fb9986d4c53ea620, 0x2c58b862c5ca162e59b172c48b962d5cb163e58b17, 0x26964934b249a5924c2c926964934a249a5824d2c9]

private theorem cert_words168_341 : valid 168 341 words168_341 :=
  valid_of_cover 168 341 words168_341 11 107 [(1,6), (2,6), (3,6), (4,6), (5,6), (6,6), (7,2), (8,6), (9,6), (10,6), (12,3), (13,6), (14,2), (15,6), (17,6), (18,6), (20,6), (21,2), (23,6), (24,3), (26,6), (28,2), (29,6), (35,2), (36,3), (40,6), (42,2), (43,6), (45,6), (56,2), (58,6), (59,6), (70,2), (72,3), (84,1), (91,2), (105,2), (119,2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words341_168 : Fin 4 → ℕ :=
  ![0x400805002004008010021040080120200400c0100200400801002004008010020044080100200400800, 0x1b78ae1236f15c246de2b848dbc57091b78ae1236f15c246de2b848dbc57091b78ae1236f15c246de2b848, 0x1bf9bf33e6f5deb577faff49fbdd73a7f58eb1f77e57cae3df2ba4edbe97d31a7fcefb7f73ec746fb3f27b, 0xc6a4c4e2d782d0ac02600dec9272cc83cfb8f02aaad55583c77cf14cd3924fec01900942d07ad9c8c958d]

private theorem cert_words341_168 : valid 341 168 words341_168 :=
  valid_of_cover 341 168 words341_168 9 38 [(1,15), (2,15), (3,15), (4,15), (5,15), (6,15), (7,15), (8,15), (11,15), (12,15), (13,15), (14,15), (15,15), (16,15), (19,15), (24,15), (26,15), (29,15), (31,5), (32,15), (33,15), (48,15), (52,15), (62,5)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order2036 : HasMH 128 2036 :=
  construct words168_341 words341_168 cert_words168_341 cert_words341_168 (by decide +kernel)

private def words258_299 : Fin 4 → ℕ :=
  ![0x22aaaaa28a28a2aa28a2aaa8aa8aaaa28aa8a2aa2aa28aaaaa8aaaaaaaa8a28aa, 0x41001001040000040000000041040040000041041040041040001001000041, 0x2ebffaababfeeefaeefaabaeaeafbafebeafbafefeffffaeefaeeeabfbffaabee, 0x1ff5df5f77d75df7f7ff77ff5d75ffdf7df75fffff5dfdd7ddf7ff7dfdff7ff5f]

private theorem cert_words258_299 : valid 258 299 words258_299 :=
  valid_of_cover 258 299 words258_299 17 167 [(1,42), (2,42), (3,21), (4,42), (5,42), (6,21), (9,21), (12,21), (43,2), (86,2), (129,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words299_258 : Fin 4 → ℕ :=
  ![0x7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdfff, 0x0, 0x40000010000000002001000000000200100000040000010008004002001, 0x7ffbffdffefff7fffffdffffff7ffbfffffffff7ffbfffffffff7fffffdffffffffffffffff]

private theorem cert_words299_258 : valid 299 258 words299_258 :=
  valid_of_cover 299 258 words299_258 2 150 [(1,132), (5,132), (13,11), (23,12), (65,11)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order2228 : HasMH 128 2228 :=
  construct words258_299 words299_258 cert_words258_299 cert_words299_258 (by decide +kernel)

private def words211_362 : Fin 4 → ℕ :=
  ![0x12103444099643c703487aa71a51a81ed3d141d902bd8d2f7373, 0x4ffffff7fdc7ffae9fff7fbfeffdff7ffffdfffff9dff37e9e6fe, 0x7effffbffffe9bdfefeffefddedbe7fffbeaeffeeff56fbffffde, 0x442795c42c015f268327738589d54614ead9860cd009d25a9e482]

private theorem cert_words211_362 : valid 211 362 words211_362 :=
  valid_of_cover 211 362 words211_362 19 100 [(1,15), (2,15), (4,15), (5,15), (7,15), (8,15), (10,15), (11,15), (13,15), (22,15), (25,15), (26,15), (29,15), (43,15)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words362_211 : Fin 4 → ℕ :=
  ![0x1150115540401110145505545041414451041101540100040154044104511414105155055140444010155440545, 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x802a8088208a2282820a2aa0aa2808880202aa880a888a808aaa02008880a2a82aa2820a0a228820880aa0080]

private theorem cert_words362_211 : valid 362 211 words362_211 :=
  valid_of_cover 362 211 words362_211 11 33 [(1,90), (2,90), (4,90), (7,90), (181,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order2292 : HasMH 128 2292 :=
  construct words211_362 words362_211 cert_words211_362 cert_words362_211 (by decide +kernel)

private def words73_584 : Fin 4 → ℕ :=
  ![0x147811a48004962078a, 0x881ae11484a21d6044, 0x306404a37b14809830, 0x1ffffffffffffffffff]

private theorem cert_words73_584 : valid 73 584 words73_584 :=
  valid_of_cover 73 584 words73_584 7 21 [(1,24), (2,24), (4,24)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words584_73 : Fin 4 → ℕ :=
  ![0x1010000000000010100000100000000000000010000010001000000010100010101010001010000000100010000010000000000000001000001010000000000010100000000, 0x1000100000001010101000000000000010000000101000100000100000100000000000000000000000001000001000001000101000000010000000000000101010100000001000100, 0x10000000100000000000001010001000101010000000001000000010001000001000000000100000100010000000100000000010101000100010100000000000001000000010000, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101]

private theorem cert_words584_73 : valid 584 73 words584_73 :=
  valid_of_cover 584 73 words584_73 7 167 [(1,24), (2,24), (3,24), (4,24), (5,24), (6,24), (8,24), (10,24), (11,24), (13,24), (15,24), (16,24), (17,24), (20,24), (22,24), (23,24), (25,24), (26,24), (32,24), (43,24), (50,24), (52,24), (55,24), (59,24), (73,2), (146,2), (219,2), (292,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order2628 : HasMH 128 2628 :=
  construct words73_584 words584_73 cert_words73_584 cert_words584_73 (by decide +kernel)

private def words124_535 : Fin 4 → ℕ :=
  ![0x19e94c4100c0a88122a060004642e20, 0xe63cbdd2ff7b5bb6ddf7b75fb9fd7f9, 0xfdd3c33feab7b74ff65e5dafff8f886, 0x200000004000000080000001]

private theorem cert_words124_535 : valid 124 535 words124_535 :=
  valid_of_cover 124 535 words124_535 35 39 [(1,10), (2,5), (3,10), (4,5), (5,10), (6,5), (7,10), (10,5), (11,10), (12,5), (14,5), (15,10), (20,5), (22,5), (28,5), (30,5), (31,2), (44,5), (60,5), (62,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words535_124 : Fin 4 → ℕ :=
  ![0x5a7e95f77debded6a5395f7a9eef2fda7adfbd39dad297afed4bd9f5ff6d5bf7b7b73b5a77dda5792e7fdcaf3ffef6f7e72debf69fa5afeb57f7ffbdce7ad5b57fcbf6, 0x587e91567de9ccc6841957681e4b0fd22acfbd3998d0832aed03c961fa4559f7a7331a10655da0792c3f48ab3ef4e663420cabb40f2587e91567de9ccc6841957681e4, 0x4e739ce739ce739ce739ce739cf739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739cef39ce739ce739ce739ce739ce73, 0x142d095254a5ad4a421095290a4a1694294b5a1094a10b4ad485a9695a5495a52b52129425494250a42d484a16b4a56b4214a5a50b4296a5256b5a94842949525685a4]

private theorem cert_words535_124 : valid 535 124 words535_124 :=
  valid_of_cover 535 124 words535_124 4 134 [(1,106), (2,106), (3,106), (5,53), (6,106), (10,53), (107,2), (214,2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order2636 : HasMH 128 2636 :=
  construct words124_535 words535_124 cert_words124_535 cert_words535_124 (by decide +kernel)

private def words42_817 : Fin 4 → ℕ :=
  ![0x3fdf7fffff7, 0x17466b40c03, 0xa18004088, 0x1a58044088]

private theorem cert_words42_817 : valid 42 817 words42_817 :=
  valid_of_cover 42 817 words42_817 11 23 [(1,6), (2,6), (3,3), (5,6), (6,3), (7,2), (9,3), (10,6), (14,2), (18,3), (21,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words817_42 : Fin 4 → ℕ :=
  ![0x149c70ac0790367c413eb09106dadefc4d0590bf76d5359d854b28f20dfa3eac4cb89518f0c273bbdf8b35dcd289a5d8b10d986642347e96472ceef347e777380c3c42a470c8d5717ed13c514a86a6b2a5bbf52682e8fde96d82a435e208fbb027c0d430e4a1, 0x129df170463253ae2e08d64a37c5c11ac84ef898235929df17046b2539e2e08d64a77c5c11ac94ef8b8235129de17044b253be2e00d64a77c5c11ac94ef838234929dd17042b2533e2e08d64877c5811ac14ef8b8235929db17046b252be2e08d64a77c5411ac, 0x1eb63cf53f02fc883bee1476af925a102a2fa6d40894aca6a7ab5d30dd205c55333c76af70f2f8c446074c0232c765a070ef667993dc39169bad3104cb81088c6d3c39d5b8b332a0e813ec32cb579194d42440bd97d350212927ddb8a0df7064fd07f2bc71b5f, 0x40000000000800000000010000000000200000000004000000000080000000001000000000020000000000400000000008000000000100000000002000000000040000000000800000000010000000000200000000004000000000080000000001]

private theorem cert_words817_42 : valid 817 42 words817_42 :=
  valid_of_cover 817 42 words817_42 9 454 [(1,63), (2,63), (3,63), (4,63), (5,63), (6,63), (7,63), (10,63), (12,63), (13,63), (14,63), (19,21), (20,63), (38,21), (43,9), (86,9)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order3436 : HasMH 128 3436 :=
  construct words42_817 words817_42 cert_words42_817 cert_words817_42 (by decide +kernel)

private def words550_331 : Fin 4 → ℕ :=
  ![0x11d23a6748e90d23a47c8e91d23a474ae91d22a4748e11d23a0748e93d23a4648e91d23a4748e91d21a4748e91d23ac748e91d23a4548e91c23a4740e91d23a4748c91d23b, 0x3ff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbffffeffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7fe, 0x3ff7fedfdffbef7feff5ffbff7feffddfbff7eeffdffbff7febfdffbdf7fefedffbffffeffdffbff7feffdffbff7fe7fdffbff7feffdffbfe7feffdffbff7feffdffbff7ff, 0x11da3b6768ed0da3b47e8ed1de3b476aed1da2b4768e51da3b0768ed3da3b4668ed1da3b476ced1da1b4768fd1da3bc768ed5da3b4568ed1ca3b4760ed1da7b4768cd1da3b]

private theorem cert_words550_331 : valid 550 331 words550_331 :=
  valid_of_cover 550 331 words550_331 3 367 [(1,20), (2,20), (4,20), (5,20), (7,20), (8,20), (10,20), (11,20), (13,20), (16,20), (19,20), (20,20), (22,20), (23,20), (25,5), (26,20), (29,20), (31,20), (32,20), (35,20), (46,20), (50,5), (52,20), (53,20), (55,4), (58,20), (73,20), (91,20), (92,20), (100,5), (110,4), (175,5), (275,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words331_550 : Fin 4 → ℕ :=
  ![0x71afefd74a5d4bc4fa6bdc19fee5bfefb2bbfb7dd9bbedfdd4df7fda77f983bd65f23d2ba52ebf7f58f, 0x4febfef34b164ee4df6ffddb8be77eff3837e77d5d5efdbd7e371f99e7f34714f5ffb9f976f38c4bd8e, 0x7feffff74b5f4fe4ff6ffddbffe7ffffbabfff7dddfffdfdfeff7fdbf7fbc7bdf5ffbdfbf7ffbf7fd8e, 0x7feffff74b5f4fe4ff6ffddbffe7ffffbabfff7dddfffdfdfeff7fdbf7fbc7bdf5ffbdfbf7ffbf7fd8e]

private theorem cert_words331_550 : valid 331 550 words331_550 :=
  valid_of_cover 331 550 words331_550 22 316 [(1,55), (2,55), (4,55), (7,55), (11,55), (14,55)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order3524 : HasMH 128 3524 :=
  construct words550_331 words331_550 cert_words550_331 cert_words331_550 (by decide +kernel)

private def words104_817 : Fin 4 → ℕ :=
  ![0xfef7febffdffefff7efbffdffe, 0x105982c41721b004882c40620b, 0x5d5ae3d616b8b4c4af2c706a8a, 0x13789bc5de26f03689bd4ce36f]

private theorem cert_words104_817 : valid 104 817 words104_817 :=
  valid_of_cover 104 817 words104_817 3 35 [(1,6), (2,6), (4,3), (5,6), (7,6), (8,3), (10,6), (11,6), (13,2), (14,6), (16,3), (17,6), (19,6), (20,3), (23,6), (26,2), (28,3), (29,6), (32,3), (34,6), (52,1), (56,3), (65,2), (68,3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words817_104 : Fin 4 → ℕ :=
  ![0x13ddf37ac6ff53ffee19ff4b77ede5ffcddef9bbf77b7bdf5f54ebef3bffe3afece7fd5c9fad97ffbbfab7dfddf9fa5fbf53bfae6cf74effe5d3defb7efeff73d9ebdf3f476fad7ff7ec9fe5b7fc7e7baedfffcbea3dbfdff7f866f75fbeaf9bd67a7fc7cf5ac, 0x1eb63cf53f06fc883bee1476af925a102a2fa6d40896aca6a7ab5d70dd205c553b3c76af70f3f8c446074c0232c765a074ef667993dc39169bad3114cb81088c6d3c39d5b8b332a0e813ec32cb579194d42440bd97d370212927ddbca0df7064fd07f2bc71b5e, 0x13d4327a864f50c9ea193dc327a864f51c9ea193d4327a864f50c9ea193d4327a864f50c9ea193d4327a866f50c9ea193d4327a864f58c9ea193d4327a864f50cbea193d4327e864f50c9ea993d4327a874f50c9ea193d4327a864f50c9ea193d4b27a864f50c, 0xd620e8fb949ac41d1f72935883a3ee526b10747dca4d620e8fb949ac41d1f72935883a3ee526b10747dca4d620e8fb949ac41d1f72935883a3ee526b10747dca4d620e8fb949ac41d1f72935883a3ee526b10747dca4d620e8fb949ac41d1f72935883a3ee53]

private theorem cert_words817_104 : valid 817 104 words817_104 :=
  valid_of_cover 817 104 words817_104 9 454 [(1,63), (2,63), (3,63), (4,63), (5,63), (6,63), (7,63), (10,63), (12,63), (13,63), (14,63), (19,21), (20,63), (38,21), (43,9), (86,9)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order3684 : HasMH 128 3684 :=
  construct words104_817 words817_104 cert_words104_817 cert_words817_104 (by decide +kernel)

private def words1002_181 : Fin 4 → ℕ :=
  ![0x36cb69a7cb2cb2df68a78a79b78a6cf6da38a2de2832de2cb6ce39a3cb78f7cb7cb39e28a28a7cf38a38b69b7df29a69a6cb79f39f3db39f68b6de39e6ce79a6ce69b68e3de29b38b29b29a3ce79e79f28a39e39b7db2ca7df7df69b3ca3ca2da3cb79b6ce3cf68f35f68f7db78e2ce7da39a7da7de28f3cf3ca79e3ce2, 0x2bae3aebae38e3aeb8ebaebaeb8e38e38e3aeb8e386b8ebaeb8e38e3aeb8eb8ebaeb8eb8ebae38e3ae38e3ae38eb8e3ae38eb8eb8eb8e3ae38e38eb8e38e38ebaebae3aebaeb8ebae3ae3ae3aeb8ebae3aeb8ebaeb8ebaeb8e3ae3ae38e3ae3ae38ebaebae38e3ae32ebae38ebaebaebae38e38e3ae38ebaeb8e38eb8e2, 0x3ded5b6ee514f173f04e26e37c0c5c35d622495210fbdab6ddca29e2e7e09c4dc6f818b86bac4492a421f7b56dbb9453c5cfc1389b8df03170d75889254843ef6adb7728a78b9f8271371be062e1aeb1124a9087ded5b6ee514f173f04e26e37c0c5c35d622495210fbdab6ddca29e2e7e09c4dc6f818b86bac4492a420, 0x934965934d34d24975975964975934925d75d25d7cd25d34935d65d34974934934d65d75d75934d75d74964924d65965934964d64d24d64974925d65935965935964975d25d64d74d64d65d35965964d75d65d64924d35924924964d35d35d25d34964935d34974da4974924975d35925d65925925d74d34d35965d35d]

private theorem cert_words1002_181 : valid 1002 181 words1002_181 :=
  valid_of_cover 1002 181 words1002_181 11 911 [(1,166), (2,166), (3,83), (5,166), (6,83), (10,166), (15,83), (30,83), (167,2), (334,2), (501,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words181_1002 : Fin 4 → ℕ :=
  ![0xaee1feaf730dffb6f6bc7bfff7ff6ee6dbfcdffefe7ef, 0x1777f7b55fffb676fcbc7947dffafb7df7fcf77e95fe7f, 0x1d99e85fa8cf698d93d7bef820850d939a433a817a1990, 0x1571f5b54cff2414d8bc394758f0b935f6c03354941c55]

private theorem cert_words181_1002 : valid 181 1002 words181_1002 :=
  valid_of_cover 181 1002 words181_1002 3 121 [(1,45), (2,45), (4,45), (7,45)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order4732 : HasMH 128 4732 :=
  construct words1002_181 words181_1002 cert_words1002_181 cert_words181_1002 (by decide +kernel)

private def words792_423 : Fin 4 → ℕ :=
  ![0xb89652e25c4a8c722e24c5f89612ea5c4a8970ae64e5b89e12e25c4a88702e34cdbc9612e25c4aa8702e24c7b89692e27c4a88742e25c5b8d632f25c4e88712ea4c5b8961ae65e4b88f02e24d5b89612e25ccac8703e24c5ba9712e25c6a98782e26c4, 0xfedefafe7eeefcfebef6fffefefafe7eeefcfebef6fffedefefe7eeefcfebef6fffedefafefeeefcfebef6fffedefafe7efefcfebef6fffedefafe7eeefefebef6fffedefafe7eeefcfefef6fffedefafe7eeefcfebefefffedefafe7eeefcfebef6fe, 0x12005018110020041080101200501811003004108010120050181100200410801012005018110020041080101200501811002004109010120050181100201410801012005018111020041080101200501811002004108010121050181100200410801, 0x8100201009010101018100011000040301010001011001000201018141200101000301000041011108050101010040000109010201018001000008010101000141201100000001010100210108050201000101210001050001008040010101040100]

private theorem cert_words792_423 : valid 792 423 words792_423 :=
  valid_of_cover 792 423 words792_423 47 455 [(1,30), (2,30), (3,10), (4,30), (5,30), (6,10), (7,30), (8,30), (9,10), (10,30), (11,6), (12,10), (13,30), (14,30), (15,10), (16,30), (18,10), (19,30), (21,10), (22,6), (24,10), (26,30), (27,10), (28,30), (30,10), (31,30), (33,2), (36,5), (37,30), (39,10), (42,10), (44,6), (48,10), (55,6), (57,10), (63,10), (66,2), (72,5), (73,30), (77,6), (78,10), (84,10), (88,6), (93,10), (99,2), (110,6), (111,10), (117,10), (121,6), (126,10), (132,2), (144,5), (165,2), (198,2), (219,10), (231,2), (252,5), (264,2), (297,2), (330,2), (363,2), (396,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words423_792 : Fin 4 → ℕ :=
  ![0x7ffffffffffaffffffffffddeffffbfffefbffffffeff7f7fdfeffffffcffffffbfdfedfffbfffefffbffdfeff7fbf7feff7fbfdfe, 0x1, 0x402010080502010080402210080402010480402010080c0201008040301008040201208040201008440201008040a01008040200, 0x4351b2753da086a364ea79c00d4689d4e7821a8d92a96f04150b2753dc086a360e87ac10d06c9c4f782188c9329af0425132351df]

private theorem cert_words423_792 : valid 423 792 words423_792 :=
  valid_of_cover 423 792 words423_792 2 212 [(1,138), (3,46), (5,138), (9,23), (15,46), (45,23), (47,6), (141,2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order4860 : HasMH 128 4860 :=
  construct words792_423 words423_792 cert_words792_423 cert_words423_792 (by decide +kernel)

private def words321_982 : Fin 4 → ℕ :=
  ![0x1b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6, 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, 0x1bedfffb6db7dfeffefbefb7fb6dbedb7dfedbfdbfdbffb7dfffbfffedfefbefb6fb7dffffedb7fbf, 0x1f7fb6dffffefb7db7df7dfedffff7ffefb7ff6ff6ff6dfefb6df6db7fb7df7dffdfefb6db7ffedf6]

private theorem cert_words321_982 : valid 321 982 words321_982 :=
  valid_of_cover 321 982 words321_982 11 146 [(1,106), (2,106), (3,53), (6,53), (107,2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words982_321 : Fin 4 → ℕ :=
  ![0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, 0x15d55fd75d55d77ddf7755fdd5f77dd5557777d7d5dff557f575fd7d55dd55df5f7df57fd5df5fffddd5fdfd77d7d775f5d7555d57ddfddff7d555dfd5df7f577fff5d5775775ff7ffdf7d7ddf5f5df5757f775557d77f55fd75d7d77ff77ff5f57dfd5ffd577f5f5dddffff75dd7f757fddd775df7ff7df57ff7f, 0x2eafeeaaafbfeefeefaaeaabaebebbafafbafefeaeefffebeeaffabefbebeeaaeeaafafebabfaabfeeafafbbbaaaaefbbeaefeabbbeefbaeaaebafeaaeafeffeafbeffefbaeebbbfeaefebbaeffffbbbafafeeabffabfbeafaffeeffeebebaebfaafeebeaaaeefeaeafbafafbbebefbffeffaeeaeeabafffeeafee]

private theorem cert_words982_321 : valid 982 321 words982_321 :=
  valid_of_cover 982 321 words982_321 5 393 [(1,245), (2,245), (4,245), (7,245), (491,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order5212 : HasMH 128 5212 :=
  construct words321_982 words982_321 cert_words321_982 cert_words982_321 (by decide +kernel)

private def words617_724 : Fin 4 → ℕ :=
  ![0x1f76fe9ff3dffd76f7fffde5dff336fbabdcb36fdbfffe633be21a97fbda78b6bfdfff7ffbe77f3ef2fb8fe7f19bdbf796fafaffffcdee9defdf75ff7efdb6fce5f57fef5affd5e9bfdd3edefd6, 0x1abde4706226562fe44b9dc2ae9c1012fdd9b419e9de650e4bda394d79a6bf22641e95c74135e3e0067bc3e7c5d5b068286aa5611f33188dcf41d9048e157db236e616ba1abc02fcae1f45511be, 0x1fab336d7c2df7d9eed5379fedffdb5ff7e7cddc3def5fbff7dfffefde7ddffbfdeef5bfc7da8fc56f8ff6bddeff7feef9efdfffefbff7ebdef0eecf9fbfeb6ffedfe7b2adde6fbed0fadb3357f, 0x179fe6794222a32f600bacc3abbd124a5d9db455e818612d789823c921f6ef12e89481c801b5eee4247bc5e345ccb3acb868ef717b3bda858f11f98288bc7d92d2b312381aa643fcbe175d435ec]

private theorem cert_words617_724 : valid 617 724 words617_724 :=
  valid_of_cover 617 724 words617_724 4 463 [(1,77), (2,77), (3,77), (6,77), (7,77), (9,77), (17,77), (21,77)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words724_617 : Fin 4 → ℕ :=
  ![0x100011101000000111011110101011100100001100000100110110011001010010110110101110000111101111110111100001110101101101001010011001101100100000110000100111010101111011100000010111000100, 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeef, 0x100011101000000111011110101011100100001100000100110110011001010010110110101110000111101111110111100001110101101101001010011001101100100000110000100111010101111011100000010111000101, 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeef]

private theorem cert_words724_617 : valid 724 617 words724_617 :=
  valid_of_cover 724 617 words724_617 11 395 [(1,90), (2,90), (3,90), (4,90), (7,90), (8,90), (14,90), (17,90), (181,2), (362,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order5364 : HasMH 128 5364 :=
  construct words617_724 words724_617 cert_words617_724 cert_words724_617 (by decide +kernel)

private def words106_1267 : Fin 4 → ℕ :=
  ![0x2aaaaaaaaaaaa8aaaaaaaaaaaaa, 0x2aaaaaaaaaaaa8aaaaaaaaaaaaa, 0xa000a88a8a2088228a88a80028, 0x104515115000505000544545105]

private theorem cert_words106_1267 : valid 106 1267 words106_1267 :=
  valid_of_cover 106 1267 words106_1267 7 91 [(1,26), (2,26), (3,26), (4,26), (53,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words1267_106 : Fin 4 → ℕ :=
  ![0x1020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080, 0x1020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080, 0x20000002040800200000000000102040010204080020008002040800004000000008100000000004000020400102000010200001000400002000810004080020008102000000004081020008102040810004081020000000040810004001020008100040000200080000408000040800204000020000000000810000000020000102040010004001020408002040800000000000400102040000004000, 0x20000002040800200000000000102040010204080020008002040800004000000008100000000004000020400102000010200001000400002000810004080020008102000000004081020008102040810004081020000000040810004001020008100040000200080000408000040800204000020000000000810000000020000102040010004001020408002040800000000000400102040000004001]

private theorem cert_words1267_106 : valid 1267 106 words1267_106 :=
  valid_of_cover 1267 106 words1267_106 12 528 [(1,90), (2,90), (3,90), (5,90), (6,90), (7,90), (10,90), (14,90), (15,90), (17,90), (23,90), (25,90), (37,90), (61,90), (181,6)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order5492 : HasMH 128 5492 :=
  construct words106_1267 words1267_106 cert_words106_1267 cert_words1267_106 (by decide +kernel)

private def words132_1357 : Fin 4 → ℕ :=
  ![0x9c255fc64e12afe3270957f19384abf8c, 0x982517c2cc128b61670955b1b304a3d84, 0xb88713e24c4a89612f25d4b99702e35c4, 0xffdffbff7feffdffbff7feffdffbff7ff]

private theorem cert_words132_1357 : valid 132 1357 words132_1357 :=
  valid_of_cover 132 1357 words132_1357 47 59 [(1,10), (2,10), (3,10), (4,10), (5,10), (6,5), (7,10), (8,10), (11,2), (12,5), (13,10), (14,10), (21,10), (22,2), (24,5), (33,2), (42,5), (44,2), (55,2), (66,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words1357_132 : Fin 4 → ℕ :=
  ![0x9e15fa260414fde4abb6aa12904218b2cd1d0d2498ddf9788e7be6e8a73b9868c6920f063e9728a31a0e9657c408354e9b90b15405f1c0da9cc43a5d1a1fa01bd7f0db3dacd53ea0bc48d3312dceddf95b09bb819e60776436a7eedced2332c48f415f2acd6f36c3faf6017e162e9708ce56c0e3e80aa342765cab0408fa9a5c1631453a5f183c1258c586773945d9f79c47a7eec6492c2e2cd346108252155b7549efca081917ea1e4, 0x1ff37fbf66517fdaeafffbe1eb36a35f6dd7fcda4fddcf9fbbefbf6eda79fda6fdf961fb73ebf6ef37aceb6f75d49ff7e9bd6f557adfbcfdb9cdeb97d3f7ff07bdff0bfbdedff3ea3fe6dd7bdefcfddfd5fbbbbbdfe707fec96f7ffddef33b3d2ef47ffeacf7fb6dffbfe3d7e567edfa8ffdfc1ebfa89f76777fceb0f59fe9eff3e3d677a77dcbcf7d9c5ef77bbd7fdf7bccfafffd65fbf2e3df7567acef2f5db75ebffcbde7d17eede4, 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, 0x1eb3283d66507ac8a0f59941eb3283566507acca0f59841eb3283d665078cca0f59941eb32c3d66507acca0f51941eb3283d66517acca0f59941eb1283d66507acca0b59941eb3283d66d07acca0f59941fb3283d66507acc80f59941eb3283d26507acca0f59949eb3283d66507adca0f59941eb3281d66507acca0f59d41eb3283d665072cca0f59941eb3383d66507acca0f79941eb3283d66547acca0f59941ebb283d66507acca0]

private theorem cert_words1357_132 : valid 1357 132 words1357_132 :=
  valid_of_cover 1357 132 words1357_132 3 905 [(1,319), (2,319), (5,319), (10,319), (23,29), (46,29), (59,11), (295,11)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order5956 : HasMH 128 5956 :=
  construct words132_1357 words1357_132 cert_words132_1357 cert_words1357_132 (by decide +kernel)

private def words412_1081 : Fin 4 → ℕ :=
  ![0x592179d9109fbb31b7113410b38173c1b1130d45707d115b135531d5b371173bb9d3c91185179b509b57d11d645194a111391c0, 0x808d1214401100185002900802020805188101010282341001371621090000101034055a00204c0c6100230100114a098510408, 0x9eaf9b15f43b7ddef66fde386a2e6d251bfb67eb8edffcbf63f77feb7906d5fdf73e8dfb6df5fdfcf5c13fb9caff7e2be7f9dad, 0x1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111]

private theorem cert_words412_1081 : valid 412 1081 words412_1081 :=
  valid_of_cover 412 1081 words412_1081 23 215 [(1,34), (2,17), (3,34), (4,17), (5,34), (6,17), (7,34), (8,17), (10,17), (12,17), (14,17), (16,17), (19,34), (20,17), (24,17), (35,34), (38,17), (70,17), (103,2), (206,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words1081_412 : Fin 4 → ℕ :=
  ![0x1ef2b9362b087de5726c5610fbcae0d8ac21f795c9b15843ef2b9362b007de5626c5610fbcaa4d8ac21f794c9b15843ef2b9362b087de4726c5410fbcae4d8a421f785c9b15843ef2b93623087de5726c5610fb8ae4d82c21f695c9b15843eb2b9362b087ce5726c5610fbcae4d0ac21e795c9915843af2b9362b086de5724c5610bbcae458ac20, 0x1fffffbfffff7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffefffffdfffffbfffff7ffffe, 0x14cd78299af05335e0a66bc14cd78299af05335e0a66bc14cd78299af05335e0a66bc14cd78299af05335e0a66bc14cd78299af05335e0a66bc14cd78299af05335e0a66bc14cd78299af05335e0a66bc14cd78299af05335e0a66bc14cd78299af05335e0a66bc14cd78299af05335e0a66bc14cd78299af05335e0a66bc14cd78299af05335f, 0x400000c000010000028000040000090000100000220000400000800001000002080004000008000010000020200040000080400100000200000400000800001000002002004000008004010000020000040000080000100000200020400000800001000002000084000008000010000020000040000080000100000200000400000800000]

private theorem cert_words1081_412 : valid 1081 412 words1081_412 :=
  valid_of_cover 1081 412 words1081_412 2 541 [(1,253), (5,253), (7,253), (13,253), (23,23), (47,11), (115,23), (235,11)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order5972 : HasMH 128 5972 :=
  construct words412_1081 words1081_412 cert_words412_1081 cert_words1081_412 (by decide +kernel)

private def words38_1497 : Fin 4 → ℕ :=
  ![0x120121088b, 0x1d138f1ff3, 0x484005, 0x756b80659]

private theorem cert_words38_1497 : valid 38 1497 words38_1497 :=
  valid_of_cover 38 1497 words38_1497 7 11 [(1,3), (2,3), (3,3), (4,3), (5,3), (8,3), (9,3), (10,3), (13,3), (16,3), (19,1), (20,3), (27,3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words1497_38 : Fin 4 → ℕ :=
  ![0x1f6ffedf6dbefb6ffeffedffdfefbfdb7dffdf7dbeff6db6fb7dfedfedf6ffefb6fb7db6fb6ff7fffdffdb6fbfffffffdbfff6ff7dbfff6dbffb7fbfdf6dffdfefbedfeff7fbfffedbffffdb6fb6df7df7fb6df6ffffbedffdf7db6df7df7df7fffdf7db7fbedb6ff7ffedf7df7ffefffdb6dbffb6dbedf6fb7fbefb7d37ff7dbedfedbfff6dbfdf6ff6dbfdb6db6dbefffdb7db6df6ffefffdfeffefb6ff7fb7fb7dfefffff6fbfdf7db7dffdbefb7db7fb6fb6ffefbfff7fb6ff6, 0x1349a69b49a4d269249b6924936da6db4d34d26db4da49269b4934d36db4d34d34d24934d36d269b6da4d249b4d34d249a4936db6926db69b4da6d269a6d32d24d369b49b6924db6934da4db6936db6db69a4936d36db4da49a49349a49a6da4d26d26d349a4924da6934d36d349369a6d36d26da6da49a6924d26da4d26d24da6db4d36d24d24da49a4d349b69a49a69b4d26db6d369a4da4da6d24d36d369b6d36d269249a49b6d349249249b4926d269b4926db49369349a6da4, 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x16db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db69b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbedb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6c]

private theorem cert_words1497_38 : valid 1497 38 words1497_38 :=
  valid_of_cover 1497 38 words1497_38 22 1429 [(1,249), (2,249), (3,249), (5,249), (6,249), (7,249), (499,1), (998,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order6140 : HasMH 128 6140 :=
  construct words38_1497 words1497_38 cert_words38_1497 cert_words1497_38 (by decide +kernel)

private def words172_1477 : Fin 4 → ℕ :=
  ![0xabbef9dde98746ee0b9f03fbeff373f35d4efd7f6d4, 0x7c4126329e7cbb17f560fca451cd9f2ca7b90a80d6b, 0x8020080020a204200004064084200082c8008400004, 0x7a9ff5eccb5d62cf8ebb58bf6ac2e67834de7b6ffc2]

private theorem cert_words172_1477 : valid 172 1477 words172_1477 :=
  valid_of_cover 172 1477 words172_1477 11 47 [(1,14), (2,7), (3,14), (4,7), (6,7), (7,14), (8,7), (9,14), (12,7), (14,7), (18,7), (23,14), (24,7), (27,14), (28,7), (36,7), (43,2), (46,7), (54,7), (86,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words1477_172 : Fin 4 → ℕ :=
  ![0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, 0x5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cbd72e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972edcb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb872e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e7cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb932e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e54b972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb97, 0x5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cbd72e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972edcb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb872e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e7cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb932e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e54b972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb97, 0x58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b562c58b162c58b162c58b162c58b162c58b162c58b162c58b162cd8b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c78b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b17]

private theorem cert_words1477_172 : valid 1477 172 words1477_172 :=
  valid_of_cover 1477 172 words1477_172 2 739 [(1,210), (3,210), (7,210), (9,210), (13,210), (23,210), (61,210), (211,3), (633,3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order6596 : HasMH 128 6596 :=
  construct words172_1477 words1477_172 cert_words172_1477 cert_words1477_172 (by decide +kernel)

private def words1112_547 : Fin 4 → ℕ :=
  ![0x1450221830101340170530703800101086029814510402107800e0b41c1510000010d05110982080501d101c149190a0100012180a301104100801a013829030141010105301541230820100341070521602900010186038905410403006801e0a40d0500000011c05101882081410d011d148181a1010103190b211105110901a1038290301401010043, 0x3aecd6feaec6ec746e74f696eeb8acd21ec67cbafef4f8fcae8cce9ed2fcd614ba42f8eeb65efebe1eb4d0b8d2da5ebae2b6487e1cf6eafed6e2f6ba363a7a4af65c56e80ee2bedc7efafc7ed646e64e687eea8adc20fc76daaefe5e8edae8dce8ec2edc705aa43e8efa74feeaf0fa5c1a9c3ca4faae2a7486f0de6ebefc7e3e6aa272a6b4be74c46e90ff, 0x1010101010101000100010101000101010101010101000101010001010101010001010101010001010101010101010001010101010101010101000001000101010101010101010101000000010101010100010001010001010101010100000101010101010100010001010101010101010101010101010101010101010101010101010100010101010001, 0x2000c5410100494105010110cd192001172500198821210929018101031983050102c5800311050501250010000143316181015891016221808125a102010008660d11000b13010c4411110594014000010dc183000163400188820300938109010121983141012c4900311141401250010001043307080105890007220809024a002001018761c10101b1]

private theorem cert_words1112_547 : valid 1112 547 words1112_547 :=
  valid_of_cover 1112 547 words1112_547 55 647 [(1,46), (2,46), (3,46), (4,23), (5,46), (6,46), (7,46), (8,23), (9,46), (10,46), (11,46), (12,23), (15,46), (16,23), (17,46), (18,46), (19,46), (20,23), (23,46), (24,23), (27,46), (30,46), (32,23), (36,23), (45,46), (46,46), (60,23), (64,23), (72,23), (92,23), (139,2), (278,2), (417,2), (556,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words547_1112 : Fin 4 → ℕ :=
  ![0x35886b3bc774a1754b9591db27fc808c8e2479c938ad0830a6d1101f2eba7e1f6a43a3da90781a28b07f7749af3ef4ae36c61db8ecefec01b2476562d517ad11c2329ee52, 0x35886b3bc774a1754b9591db27fc808c8e2479c938ad0830a6d1101f2eba7e1f6a43a3da90781a28b07f7749af3ef4ae36c61db8ecefec01b2476562d517ad11c2329ee52, 0x0, 0x35886b3bc774a1754b9591db27fc808c8e2479c938ad0830a6d1101f2eba7e1f6a43a3da90781a28b07f7749af3ef4ae36c61db8ecefec01b2476562d517ad11c2329ee52]

private theorem cert_words547_1112 : valid 547 1112 words547_1112 :=
  valid_of_cover 547 1112 words547_1112 4 137 [(1,273), (2,273)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order6636 : HasMH 128 6636 :=
  construct words1112_547 words547_1112 cert_words1112_547 cert_words547_1112 (by decide +kernel)

private def words1756_57 : Fin 4 → ℕ :=
  ![0x353b9fffdbf755f57b7f7fb7b9b1ff13b7753fffbd5fffbdfd7b5fb9f7f7b19fffbd9f3b9ffd7fddf7dbb97fd7f7df5b7df3b77dbbdf7d59751fdd95ffb9f9f5ddff7f7371ff357fd97dfd7bbfdf7bdbd79f51ffff531ddf7b3d751ff9ffb9dfb773ffbdff9fb7f9f77ddb75bfd991fb3fbb3bdd53d1f9b9ffdff7d3fd5bdd91fbfbf57fbff7b5bd3fb3dfdf973bbff779fb3ff1ff739f7ff5ff5bdf3d7df3dfd9b7fb7db131d57f7757bbb7b3d373fdbddd97f995bb31f7f5fbff7dff7b5b7d57bfbd1d777dfdf1d57ff3fff73fdddbffb7bf7bdbf79db37dd7fb6, 0xd397c1175891939fb1c2d101db9d535d4789d08651090011d945c1d3312513793017525351205014113982c922308111d35b90137029d1a71f913eb101073f73958001951b96bb8f13b11cb0110011b08981b7614a26f2713e9487b24091392351159145411001a7952024f151b35e1f115d63031f7ec70b00132a350d751f374319502010137113034dd1944df5c05d190d5591015045a20b31989211035d2a5049c0b3579d3e01bac4141cfd9e170117546b1afa3d4f943280511107c326179981299bd981ba131a990310a099441741111410169a55919391578, 0xcad6e306eeadaaaee4e6ded9cefe46ec7e8ac4b6e3fc49d3caceedc62a3ecee8a746e2ce60bac5266c2ff7da3a69e1adea6ec8cee479c2a68ef42fee48466eeaee9da08cce8eeaee26ba7ff4e8b394a4bcf8be656fafe36eafd69ef3769b7eeb4cfea466c2e058f6cca2bdfbe0b67e0ec84eefb2beefc6de3a722aac1ee4ee6e56cecbf1660a6a6af24cf8ee6ee6dc4e8e2cd7fe15cdf5aace68fdb7d3a2fcaa677ac5f25fce2e91aefd744deeafae76c6676b2eebeccfbdaf86e3df07c6f6f7a8d0ffeeccbaae0e6a9cce38abf877aed0ca5e9477cb67dfe6bad79, 0xeeeeeeeeeefefeeeeeeeefeeffeefeeeeeeeeeeeeeefeeeeefefeeeeefeeeeeeeeeefefeeeeefeeeeefeeeefeefeeefeeeffeeefeeeeeceefeeffeeeeeeeeefefeeeeeeeeffeefeeeeeeeeeeefeeeeeeeeeeefeeeeeeeefffeeeefeeeeeeefeeeeeeefefeefeeeefeeeeeeeeeeeaeeeeffeeeeefefeeeeeeeeeeeeeeeeeeeffeefeefeeefefefeeeeeefefeeeeffeeeefeeeeeeeeeeeeeeeeeffeeeeeeeeeeeefeeeeeeee6efeeeeeeeeeeeeeefeefefffeeeeeefeefeeeeeeeefeeeeeefeeeeeeeeeeeefeefeeefeeeeefeeeeeeeeefeeeeeeeeeeeeeeeeeeeeeee]

private theorem cert_words1756_57 : valid 1756 57 words1756_57 :=
  valid_of_cover 1756 57 words1756_57 7 251 [(1,146), (2,73), (3,146), (4,73), (5,146), (6,73), (10,73), (11,146), (12,73), (15,146), (20,73), (22,73), (23,146), (30,73), (44,73), (46,73), (60,73), (92,73), (439,2), (878,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def words57_1756 : Fin 4 → ℕ :=
  ![0x20048000200a3, 0x0, 0x20048000200a3, 0x1fdffb7fffdff5c]

private theorem cert_words57_1756 : valid 57 1756 words57_1756 :=
  valid_of_cover 57 1756 words57_1756 7 49 [(1,3), (2,3), (3,3), (4,3), (5,3), (6,3), (8,3), (10,3), (11,3), (12,3), (15,3), (16,3), (19,1), (22,3), (23,3), (24,3), (29,3), (30,3), (31,3), (38,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem order7252 : HasMH 128 7252 :=
  construct words1756_57 words57_1756 cert_words1756_57 cert_words57_1756 (by decide +kernel)

def orders : List ℕ := [1132, 1268, 1604, 1636, 1732, 1772, 1916, 2036, 2228, 2292, 2628, 2636, 3436, 3524, 3684, 4732, 4860, 5212, 5364, 5492, 5956, 5972, 6140, 6596, 6636, 7252]

theorem certified (n : ℕ) (hn : n ∈ orders) : HasMH 128 n := by
  simp only [orders, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact order1132
  · exact order1268
  · exact order1604
  · exact order1636
  · exact order1732
  · exact order1772
  · exact order1916
  · exact order2036
  · exact order2228
  · exact order2292
  · exact order2628
  · exact order2636
  · exact order3436
  · exact order3524
  · exact order3684
  · exact order4732
  · exact order4860
  · exact order5212
  · exact order5364
  · exact order5492
  · exact order5956
  · exact order5972
  · exact order6140
  · exact order6596
  · exact order6636
  · exact order7252

#print axioms certified

end HadamardMod128CensusPairs
