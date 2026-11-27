import Unsolved.Papers.HadamardMaskOrbit

/-!
# Eight unbordered modulus-128 Goethals–Seidel seeds

Each of the eight orders uses four integer masks encoding the negative positions. The finite lists give a
representative and orbit length for a common unit multiplier. The kernel
checks each mask under that multiplier, exhaustive displacement coverage,
and the four autocorrelations at every representative.
-/

namespace HadamardMod128OrbitSeeds
open HadamardMaskOrbit HadamardMaskCheck HadamardModular

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def masks1169 : Fin 4 → ℕ :=
  ![0x0,
    0x48204245480608188860054b012044a020200a1104589922c40186041808724443010644117204c1800c18a170e4c2172c580150e40b000800b050614a830c5c18428101950e581910808b8204083910a000052c50a12240ca912a5c290241ca872c1ca10004c9812e481172c5401020540032c108850e109832610291285cb840e0490324449050e488912a4ca050a0c080,
    0x1fbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7eedfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7ebdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7e7dfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7e,
    0x1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d5a3468d1a3468d1a3468d1a3468d1a3468d1a3468d9a3468d1a3468d1a3468d1a3468d1a3468d1a3468c1a3468d1a3468d1a3468d1a3468d1a3468d1a3468f1a3468d1a3468d1a3468d1a3468d1a3468d1a346891a3468d1a3468d1a3468d1a3468d1a3468d1a346851a3468d1a3468d1a3468d1a3468d1a3468d1a3468]

theorem order4676 : HasMH 128 4676 := by
  let a := masks1169
  apply HadamardMaskCheck.of_masks (n := 1169) (a 0) (a 1) (a 2) (a 3)
  exact four_autocorr_of_cover 128 (a 0) (a 1) (a 2) (a 3) 2 585
    [(1, 249), (3, 249), (5, 249), (7, 83), (15, 249), (35, 83), (167, 3), (501, 3)] 0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private def masks1327 : Fin 4 → ℕ :=
  ![0x68d5e666b839686c8e815ac77c913cf195b9815777cce47f7be496564be0ea13d663dac3c102267f2f3bf0b4bc643ffb7a8ea87497693669618fbc41a99c530bf66c685ee689a40aa0075149582c7bae5daa0e8faa458a21cbe56d751ffaafda6e9885e9c9902f35c66a7dc20e7969936916d1ea8ea12003d9c2d2f0230b019bbf7c3ca4399437a8f82d9596d82101d8cc11157e625670c376c11ca57e8ec9e963e2999854e8,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe]

theorem order5308 : HasMH 128 5308 := by
  let a := masks1327
  apply HadamardMaskCheck.of_masks (n := 1327) (a 0) (a 1) (a 2) (a 3)
  exact four_autocorr_of_cover 128 (a 0) (a 1) (a 2) (a 3) 9 295
    [(1, 663), (3, 663)] 0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private def masks1423 : Fin 4 → ℕ :=
  ![0x6880814091027044824200482a00202081096008000064d408d85000080108409046009228001080011000042820b2200080f280230000100080000200c121008201642800058249088400000200c10010420200000404600c801850ca08080000118000ae0cc001084a0400401402004000c010040000091001a003090200009048000228204c800005002281082086008084200141011000480000a00300100200201914080001040005600120381044a0,
    0x7adcf3e1fb5ef857ffdb36fdefc4677bffbff7ca1f38fff7ecfbf4307d7f7acefeff9efaaf3ab19c47ff1e85ababbe7fede4fecfbf641f507ff76fff6eddb5f8fef9ffbfc7bdfbdd8caf5fdccb02d7e4757aefef43acc567dcced9decffd6fbabdf7f874ffade4ffcaef6c3456bf63116fbaeb7a7cffbfaf7cedf7b7df23fe90fafcbb92bbeadebfb47fcef3af8ba6e795b49cef73ebf7f1e4ce5458e76fad312b766bd9fdaaecbb351e9df0a5767c3ee6a0,
    0x177f7ebf6efd8fbb7dbdffb7d5ffdfdf7ef69ff7ffff9b2bf727affff7fef7bf6fb9ff6dd7ffef7ffeeffffbd7df4ddfff7f0d7fdcffffefff7ffffdff3edeff7dfe9bd7fffa7db6f77bfffffdff3effefbdfdfffffbfb9ff37fe7af35f7f7ffffee7fff51f33ffef7b5fbffbfebfdffbfff3feffbfffff6effe5ffcf6fdffff6fb7fffdd7dfb37ffffaffdd7ef7df79ff7f7bdffebefeefffb7ffff5ffcffeffdffdfe6ebf7fffefbfffa9ffedfc7efbb5e,
    0x7ffefbfdffdefef7fffbb6fdffecff7fffffffcadf3dfff7fefbfcb0ffff7eeffffffffebfbbf59ce7ff1fb7afbffe7fffedfecffff4df55ffffffff6efdbdfbfefbffffefbffbfddebfdfdffb77d7e5fd7aefff53ffcf7fddfedffeeffd6ffafffff8f7ffede4ffebfffe75f6bf7737effbebfeffffffaf7dedffb7dfe7ffdffbfcbfdfbffefebfbcffcffbaf9fefe7f7bd9efff3fbf7fbffde7f7ee76fbd37bbf76fddfdfefebb775fbffee5ff7ebfe7b6]

theorem order5692 : HasMH 128 5692 := by
  let a := masks1423
  apply HadamardMaskCheck.of_masks (n := 1423) (a 0) (a 1) (a 2) (a 3)
  exact four_autocorr_of_cover 128 (a 0) (a 1) (a 2) (a 3) 2 712
    [(1, 237), (3, 237), (5, 237), (9, 237), (13, 237), (15, 237)] 0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private def masks1437 : Fin 4 → ℕ :=
  ![0x4935d2ddbdd679edf2edfcde5ba5be6dbe977b7cbae96dfe4df7b74df6fe4b2cf7fb25decff69efd37b77b659e6deefe5d6cbfdfe79fdd6dffdf7ffa492693693e9aebb6d359bcba7d2ffacb34ba6ffcd3dbb7dacbe6da59e5fa5f3dfb6f2fbb4dad9f7926fafdefba4bf4faf9bddf6daebbe9fedfeffff24965925b7593cf2592fb75f26b36f3df6cd6cdf4b3ed27b35fec967beff26d37d6cd37f25b7ebaf96cd7e9b6f2dfadf37936be5b3cf759b5bf5dffe,
    0x40041000008041008049041001001240049008041200008209009049001049000048208001048249001201048048200041040240241249400208009208041008049209001001049240240201040009009240209249000008240009009241048240240001049049008001209041208009208249000040240241041248201201048049000201049208201249001049001009008209248041209001240049049041001209041209249041241249249248,
    0xdb7df6dff9f6baedf6f7f9eed3e92ebeffa7fa59beb26d7e9edfb7d7df6ed26967fa696edffb3cf77fa7b3492efecfee97693ddfebaf9f49fd9e5b6edb4f37f25f3ebaff7792dd2efe6fee9259bcbfdde79bff6ed2cbfcd2c96edf7d7dbf6f2fd6c9afb34bfcbfefae92f96ef3fdedf6ebadf3ff6df7db66db69b49b59a79e4934fa5de6b37b67df4de696dd35fe4b27dee926faef66f75f64977be4d27facbb6967b2fbe6decd67ba5f2c9279e59ad92d96db6,
    0x16db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6df6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6c]

theorem order5748 : HasMH 128 5748 := by
  let a := masks1437
  apply HadamardMaskCheck.of_masks (n := 1437) (a 0) (a 1) (a 2) (a 3)
  exact four_autocorr_of_cover 128 (a 0) (a 1) (a 2) (a 3) 4 1078
    [(1, 239), (2, 239), (3, 239), (13, 239), (17, 239), (39, 239), (479, 1), (958, 1)] 0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private def masks1471 : Fin 4 → ℕ :=
  ![0x7050285883c2441c80294d08d456610820e40c2021a08b000000c15a6444513f010d8400a0350000112a1283948a4c100302c3a3640001454222c63460204f241009b00b2520b087e01240670001b4008503a2f4243b083027bb5060068ad9a41c19cc6c8e5f08a9000d8000a2404834c10500ac1105d20851a24c4208454042b08040a14dc3404000100028494894820810aa0d003090b2fd8a6230c483040180f30080cc280d041da6602100328e003140c04b3810224a,
    0x3fbdf7fd7dfd7fbdbbdbb3ffff7cbffcfd7fbbfffaf674fffff7bfffeb6bbfcbff7cbb7e7ffaffbffef7f8dfa9fbe67fddf97cd1ffff3fdb7ffdffefffdfdfffbff7d7fffff9df76df2dfb7a9ebb7eff72f759dfdafffacfff7cbfaebbf3e759feef11eff5ffffffffe377aeedfffbffbfbeff5bef7e5fe67f5d7f4dbebecfbd7f77fe9ffef1faffcbbfff6f9ef5d0fefefff779edffed3f2f57fd7fbf7e5677fbfff7bffbfefbfbcf7bdfdef2ff7fefcf7ffbdfe776fbf6,
    0x82ad3220c30b1626f06a0f321a99247c601e3c4565b00e0339d260011b08e0012d272ed438007cf8cd4cd646b3413eef0a5384c1284faa2bd9d118a1d41b011ecb40d348096020803e42c88fbd44b156a48040a09444782c040a49ff925020341e2229050201256a8d22bdf113427c0104069012cb02d37880d82b85188b9bd455f2148321ca50f77c82cd626b32b31f3e001c2b74e4b4800710d880064b9cc0700da6a23c78063e2499584cf0560f6468d0c3044cb5410,
    0x25b9b5e125fc5d31ba8813be5b5888041d4faa08fab4303e5dd71cdce329ae40b274835e4f2af2afb6d6604da9fbe63fddf83c416af91c5204fc5defad8d8a75afb457474af95f74d22df13a8eba0efe60a70186c8cc62c55a642e0699d12019f2ad01cb90ba3f58d78276ae09f993b81eb2f25b0f5242c2530c7b498214829d1d67fe993820ba34838da2421cb580560ebf5338cd9e45370304d959a55c5677fb2ef231fb8a58dbcf788554a24d6baac355b01ee162e1f0]

theorem order5884 : HasMH 128 5884 := by
  let a := masks1471
  apply HadamardMaskCheck.of_masks (n := 1471) (a 0) (a 1) (a 2) (a 3)
  exact four_autocorr_of_cover 128 (a 0) (a 1) (a 2) (a 3) 9 327
    [(1, 147), (2, 147), (3, 147), (4, 147), (5, 147), (6, 147), (7, 147), (10, 147), (12, 147), (14, 147)] 0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private def masks1583 : Fin 4 → ℕ :=
  ![0x7adce3f0f94afe04bfd37089fee844718eebf35f3b4085d3aff9bdd564353a5691a8bc8efb5f32fa0eca3011c073e60ec9abaad68ee6b2667d305b260ad8373c9252cd91cfb4d0adab8f76ba4e5debcd04b9f58d1a014343e5046b4ae87c41b8e4c68cce9cd8e27dc1e8ad29df583d3d7fa74e5062df4c28458da2910e2a4af4d20c764cb5b6c313e4af9b25f34199b2988e94aa2a6c8f9831fc77f3ac8fa0b305208ec2ea7695a353d95442600a345efd230530288e71dde8806ef13402df80ad60f038c4a0,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe]

theorem order6332 : HasMH 128 6332 := by
  let a := masks1583
  apply HadamardMaskCheck.of_masks (n := 1583) (a 0) (a 1) (a 2) (a 3)
  exact four_autocorr_of_cover 128 (a 0) (a 1) (a 2) (a 3) 2 792
    [(1, 791), (5, 791)] 0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private def masks1713 : Fin 4 → ℕ :=
  ![0x0,
    0x10482410082002410002402000002410480492480492490400080402412010012400410410490012412010090482490400000480000480410092492090092410092082410080412402402092082482410010012412082482492412082410012490490490000402400090482080000092482000002002480410492090400490002482012400490480082410402480402400482080412402002480090400492002482010002082400490492490400012492410402012480482492002002000092080410080000400410080092092080400410010480480,
    0x92492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492412492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492,
    0x92492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492412492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492]

theorem order6852 : HasMH 128 6852 := by
  let a := masks1713
  apply HadamardMaskCheck.of_masks (n := 1713) (a 0) (a 1) (a 2) (a 3)
  exact four_autocorr_of_cover 128 (a 0) (a 1) (a 2) (a 3) 13 1186
    [(1, 285), (2, 285), (3, 285), (5, 285), (6, 285), (7, 285), (571, 1), (1142, 1)] 0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private def masks1747 : Fin 4 → ℕ :=
  ![0x632c1c001f60100cd28224ce1d212ae3b6021054070880ca01a22a8298a8370f0010d30900622845204850a240e33608ab4126749e588844c3404d41005dc61200128600808e0e5c04806faa36a4008889216062503c4ab93949fa59160c29219ddbf86338091c60922d28162584a06834002b90201e119e00444122bcb8304002d03208cc110b0115048a231588288009e49008f02bad398b5c7800001ad2c0cc03c84646086c1881022c8121098809509d2098101af2324e2040600c8e4b2a21030204a4905c156a412308861070481aa34415128043ac18b00,
    0x5e2274a3d9cb657dd1285a9b0f79ee5301da85685a6d2d73f255b2b0d064ca91dfb88b320a7f5e2ab467067ee6f693e4bbf7ea2c96e159de40fcc38b4a27ffec1c52e03422b50aeb6d86d7e6ba6173bae5f517f2a768c6e20e4a07d73c242bb74114c8247076b3423dd01e9fac65991e90bb4e9c56f8338c020426941cc1765a06c63422582e5b9f82b66ecfe9211a209f896c5888c462f1e177f379c45f77545bd0c59caa580501b7d2a679128753af4e5e955eab8794f14d5fb091322862e8bba4f8cf4a71e15b31b8228ab5a4488db9ea4ceb7f107dd064938,
    0x63bc1c183f64980ef6d3a5ce3d233be7f60258d4278882ca01aa6bc6b9a8370f0013f3c9946229c523c879a248e33e0aef4936769f5c8a44f3416d65a5ddc612e2ba9ec0c08e1f5c04996fab36ac0c8d8b21686f503d6ab9f97dfa79d61fa9219fdbfb7bb9891cf5922da9163786e6e93400abb0a01ed1df30cc496bfebab8e403f1325ced510f611d4c9b3315ccecde29f6912df23bad399fdc78063a1adac8ec23ea67462efe5cc92f7c85a579ac4950bd6099147af23e5ea048640ccedb3e61030624a5945c356e412f2dce5b75581aa3f71512a9c3ae98f42,
    0x5eb274bbf9cfed7ff579db9b2f7bff5741dacde87aed2f73f25df3f4f164ca91dfbbabf29e7f5faab7e72f7eeef69be6fffffa2e97e55bde70fde3afefa7ffecfefaf8f462b51beb6d9fd7e7ba697fbfe7f51fffa769e6e2ce7e07f7fc37abb74314cb3cf1f6b3d73dd09f9fbe67df9f90bbcebcd6f8f3cd328c2edd5ec3fefe07e73476796e5fff8afe7fdfe965de7ebf9b6d7d8ad462f1f5f7f37ffe5f7f5c7bf0e7bdaa7e9745fffff67d96f777ef4e7ed55fafe794fd5ddfb8953268f2fcfba4fcef4b75e17b35b82eaffdef4d9db9eaffeb7f39fdd2e4d7a]

theorem order6988 : HasMH 128 6988 := by
  let a := masks1747
  apply HadamardMaskCheck.of_masks (n := 1747) (a 0) (a 1) (a 2) (a 3)
  exact four_autocorr_of_cover 128 (a 0) (a 1) (a 2) (a 3) 10 1223
    [(1, 291), (2, 291), (3, 291), (4, 291), (8, 291), (9, 291)] 0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

#print axioms order4676
#print axioms order5308
#print axioms order5692
#print axioms order5748
#print axioms order5884
#print axioms order6332
#print axioms order6852
#print axioms order6988

end HadamardMod128OrbitSeeds
