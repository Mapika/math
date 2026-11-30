"""Seed certificates for the modulus-19 Hadamard induction.

This is the verbatim output of `hadamard_mod_19_search.py` (fixed generator
seed, default parameters).  Keys are matrix orders.  A set bit t in a mask means
that the cyclic sign word has -1 at position t.

kind 'plain':  four words on Z_n, order 4n, autocorrelation sums 0 modulo 19.
kind 'joined': words `left` on Z_u and `right` on Z_v, order 4(u+v).

`multipliers` is the size of the multiplier group fixing the (left) words; it is
recorded for provenance only.  `hadamard_mod_19_plan.py` checks every entry.
"""
SEEDS = {
    188: {
        'kind': 'joined',
        'u': 36,
        'v': 11,
        'multipliers': 3,
        'left': [
            0x69b49b6d3,
            0x692493493,
            0xfffdf7fff,
            0xfffdf7fff,
        ],
        'right': [
            0x7ff,
            0x23b,
            0x23b,
            0x23b,
        ],
    },
    260: {
        'kind': 'plain',
        'n': 65,
        'multipliers': 12,
        'masks': [
            0x1effbdfffffef7fde,
            0x1fffffffffffffffe,
            0x1004200000108020,
            0x1ef7bdef7bdef7bde,
        ],
    },
    292: {
        'kind': 'plain',
        'n': 73,
        'multipliers': 9,
        'masks': [
            0x10080002100010116,
            0x10080002100010116,
            0x0,
            0x0,
        ],
    },
    324: {
        'kind': 'plain',
        'n': 81,
        'multipliers': 9,
        'masks': [
            0x12496c92492d924925924,
            0x11c8ac7239158e4722b1c,
            0x562f178ac5f2f15cbc5e,
            0x48001049200201240040,
        ],
    },
    372: {
        'kind': 'plain',
        'n': 93,
        'multipliers': 30,
        'masks': [
            0x1b7dbedb7ff7df6dfffbfdfe,
            0x1b7dbedb7ff7df6dfffbfdfe,
            0x49249249249249249249248,
            0x1b6db6db6db6db6db6db6db6,
        ],
    },
    428: {
        'kind': 'joined',
        'u': 106,
        'v': 1,
        'multipliers': 13,
        'left': [
            0xaed3baabaaa18ba28bccb8a02f,
            0x1a451f99f8a258d228fccfc512d,
            0x125557dd741559523cdc45c515d,
            0x2aaaaaaaaaaaaaaaaaaaaaaaaab,
        ],
        'right': [
            0x0,
            0x0,
            0x0,
            0x1,
        ],
    },
    436: {
        'kind': 'plain',
        'n': 109,
        'multipliers': 27,
        'masks': [
            0x177767bf5ee5b07ffe7dfef7d6fe,
            0x8ad9c60b17a4ffc97a3418e6d44,
            0x20202034a04800320480e6182aa,
            0x177767bf5ee5b07ffe7dfef7d6fe,
        ],
    },
    476: {
        'kind': 'plain',
        'n': 119,
        'multipliers': 48,
        'masks': [
            0x116172c572b49f1672f19db35d7fe,
            0x40002000100008000400020000,
            0x141324470b0970652b11cb15977e,
            0x10204081020408102040810204080,
        ],
    },
    596: {
        'kind': 'joined',
        'u': 148,
        'v': 1,
        'multipliers': 9,
        'left': [
            0x86c01545cc46dc461634e550042444e244d0c,
            0x4f5fc44e4e5e67de4f2574cdd6ffdd7fee475,
            0xa7f10ce0c4d6cd12a7e9fc43383135b344a9f,
            0xc0d77347ee34ba6454569774565747c422d78,
        ],
        'right': [
            0x0,
            0x0,
            0x0,
            0x1,
        ],
    },
    604: {
        'kind': 'plain',
        'n': 151,
        'multipliers': 25,
        'masks': [
            0x58ee1afeb97b655efbffdf7aa6de9d7f58771a,
            0x7ffffffffffffffffffffffffffffffffffffe,
            0x100000b8004004485241110804100020180302,
            0x53c119bc4048bed9dac37b1e243360bd3f0b2e,
        ],
    },
    652: {
        'kind': 'plain',
        'n': 163,
        'multipliers': 27,
        'masks': [
            0x608020704302ca0020111080004340000001084,
            0x803008001105100050048a5480100001201c0808,
            0x0,
            0x484411b040080100002020032420015002600042,
        ],
    },
    668: {
        'kind': 'joined',
        'u': 138,
        'v': 29,
        'multipliers': 11,
        'left': [
            0x2596dbe5b65a6db6d96596596d96d165b6d,
            0x93493cd34d34924924d24d64934da4934c,
            0x3befbefbefbefbefbcfbefbafbefbefbefa,
            0x2fbe79ee9ee9e79a6befbaebe6be6bae9a7,
        ],
        'right': [
            0x0,
            0x0,
            0xc2edd0c,
            0x13d122f2,
        ],
    },
    756: {
        'kind': 'plain',
        'n': 189,
        'multipliers': 54,
        'masks': [
            0x4c2c122944934324985924d28906964934b049a5924d2c8,
            0x1b7dbfdb6fbfdb6df6fb7fbedf7db7dbedf6ff7dbeff6fb6,
            0x1b2d36d969b6cb4db65a6db2d36d969b6cb4db65a6db2d36,
            0x1000040001008000001008040001008040200,
        ],
    },
    892: {
        'kind': 'joined',
        'u': 222,
        'v': 1,
        'multipliers': 18,
        'left': [
            0x29a69a69a49a69a69a79a69a69a61a69a69a6da69a69a6ba69a69a68,
            0xd3c535d3775c715f1cf3d51cf5dd15d14734f5dd54755575f3557df,
            0x1a6bae8ae8aa9aeaa69ae8aebaaa268a6ba69e28aa9a288aaaeaa2ab,
            0x1341b4d24b96196d164041a65061a6936984956536d86d84914da450,
        ],
        'right': [
            0x0,
            0x0,
            0x0,
            0x1,
        ],
    },
    932: {
        'kind': 'plain',
        'n': 233,
        'multipliers': 29,
        'masks': [
            0x5dfcabfd6367bff9db539f4fb3ffefe1f9b7ddd7b5fb9d7ff7d7fffffe,
            0x5dfcabfd6367bff9db539f4fb3ffefe1f9b7ddd7b5fb9d7ff7d7fffffe,
            0x10c0281003210090000396448140648041104016a18a0948610189115e,
            0x10c0281003210090000396448140648041104016a18a0948610189115e,
        ],
    },
    956: {
        'kind': 'plain',
        'n': 239,
        'multipliers': 17,
        'masks': [
            0x256ed57ad77b0ed844efaf4ff3d3fb5e53ef23a9698d3b4cffb7eb7f3efe,
            0x2489c15a0008c9230ac8c134ba374c2827b20e0228d8cf8b41b000608142,
            0x600108c0000a08004804000011004400200000488800088f10004820c2,
            0x47649612d9f1165851370409b502fa5ec88d012072003a54ae87f9a926b0,
        ],
    },
    980: {
        'kind': 'plain',
        'n': 245,
        'multipliers': 42,
        'masks': [
            0x443100610806200c2110c40184221880208443100410806200c2100c40104,
            0x171ff21596ebfe62b2dc7dc85e5b8fb98bcb75ff31796ebee62b2dd7fc85e4,
            0x12142001024284002048508004090a10008121420010242840020485080040,
            0x1a3429c1234695182468d2a7048d1a546091a3428c1234695382468d0a7048,
        ],
    },
    1036: {
        'kind': 'plain',
        'n': 259,
        'multipliers': 108,
        'masks': [
            0x69d3a74e993a74e9d3874e9d3a75e9d3a74e953a74e9d3e74e9d3a76e9d3a74e8,
            0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
            0x162c58b162c58b162c58b162c58a162c58b162c58b162c18b162c589162c58b16,
            0x1020408102040810204081020408102040810204081020408102040810204080,
        ],
    },
    1100: {
        'kind': 'plain',
        'n': 275,
        'multipliers': 100,
        'masks': [
            0x42108021084010842008421004210802108401084200842100421080210840108420,
            0x7fffffbfffffffffffeffffff7fffffbffffffffffffffffffffffffbfffffffffffe,
            0x7beef5bfbff3def7ddeb7f7fe7fdefbbd6fefdcffbde77adfd7f9ff7beef5bdbff3fe,
            0x2000021080010040000421004200800008400084000000100401080200000108020,
        ],
    },
    1276: {
        'kind': 'plain',
        'n': 319,
        'multipliers': 70,
        'masks': [
            0x23b4768ad1da3b4768ed1ca3b47686d1da3b0768ed1da3b4768ed1da3b4768ed19a3b4768ed1da3a,
            0x100204400801202004018010020840080140200402801002104008018020040480100220400800,
            0x130f00bb14019acb46301042c29ce59a65781f1553056149a44886b4bc77d39928266fd502bf0736,
            0x130f00bb14019acb46301042c29ce59a65781f1553056149a44886b4bc77d39928266fd502bf0736,
        ],
    },
    1340: {
        'kind': 'plain',
        'n': 335,
        'multipliers': 66,
        'masks': [
            0x4e73dfe77dcf739eef7dfeff9ff739ff7bbdef7fdf779def7bef73fff73fcef3dde7bfff7fddff3dfffe,
            0x100001204a10043421000214050108029420204a0090a1004a421405010a5210890942009025294252,
            0x0,
            0x31ad6358d6b18d6b58c631ac6b18c6318d6b1ad6b1ac631ac635ad6b5ac6b1ad6b58c635ac6358d631ac,
        ],
    },
    1492: {
        'kind': 'plain',
        'n': 373,
        'multipliers': 93,
        'masks': [
            0x165b3197c3f0b6446ad416fdc34f6f7e0898263aa71855212a8639571906441fbdbcb0efda0ad5889b43f0fa63369a,
            0x16fbf7dfdff6fec4fafd17fde34fffffa8d8e67fe73ddf756b96ff577f3f7e9fbdbffeffdfdafdbfbb67f1fb673ebe,
            0x0,
            0x0,
        ],
    },
    1508: {
        'kind': 'plain',
        'n': 377,
        'multipliers': 84,
        'masks': [
            0xa5f07ac64c98ee6ba2084164a38f9749ef1e2173a137ccab700fe8d5ec9c25b46839eb6d77feeaa2339bb65687e16a,
            0x10009004002081000804400200300080050020010808004042001002800400300100088040020410008024002000,
            0x17f1faf29fbf7795f5dfffafb7c7e5bf732f2de8d5fd4f75cbfb7b76ff57fda6fafee95fb4f459fdbfe645fdbf93ef6,
            0x17f1faf29fbf7795f5dfffafb7c7e5bf732f2de8d5fd4f75cbfb7b76ff57fda6fafee95fb4f459fdbfe645fdbf93ef6,
        ],
    },
    1556: {
        'kind': 'plain',
        'n': 389,
        'multipliers': 97,
        'masks': [
            0x6304f2311f3e6a5e24408fa467a49a2e537345005a3855087bd578e97fd74c4d62e9b6867683bf76e16a60c1dcec37ce6,
            0xe3acfef79f7efb7e2e40efa4f7fcfa6efff3f7ebdeb95dbefff57debffdfecddf7edb7be77f3fffee37af8dffeee7fdee,
            0x210062200138284e20000c0460849204113201000a105400209158a10a040c002268300436823f62e04820418420328e2,
            0x6304f2311f3e6a5e24408fa467a49a2e537345005a3855087bd578e97fd74c4d62e9b6867683bf76e16a60c1dcec37ce6,
        ],
    },
    1588: {
        'kind': 'plain',
        'n': 397,
        'multipliers': 99,
        'masks': [
            0x17ffb45ddf3ff9f37db7ffff7effebfaff37f67f24ffbd9ee75ff19dbbbfc4fd77daffdadf7a7caedebb4f1b9dfffffdde1e,
            0xfe15bf6b6ffbffffaeba7f5e9e57fc72dfddbb7df99d7ff59ff6ff7ddf7ffef9cf7ef2f76bfd757affcfcfce2e5b57fffe6,
            0x0,
            0x0,
        ],
    },
    1652: {
        'kind': 'plain',
        'n': 413,
        'multipliers': 174,
        'masks': [
            0x408102040810204081020408102040810204081020508102040810204081020408102040c10204081020408902040810204080,
            0x1a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e8,
            0x58b162c58b162c18b162c58b162c50b162c58b162c59b162c58b162c589162c58b162c58b562c58b162c58b1e2c58b162c58b16,
            0x1fbf7efdfbf7efdbbf7efdfbf7efdf3f7efdfbf7efdfbf7efdfbf7efdfbd7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7e,
        ],
    },
    1732: {
        'kind': 'plain',
        'n': 433,
        'multipliers': 27,
        'masks': [
            0x22a04228294503106e12aae416a0a0c10230401a46d6c50413eaf62046030a20a7092014a485162c60081c602c890100e0c24200ac20,
            0x22f2472d2d47075b7ff2eafcd6b2f1d3433e621a7ff7c5ee57eef7ff7f67ab79e78b66fcbdc55fae7d0a9fe66ddd950ee7d26f72ffba,
            0x25003050401000202e0c01c40125102022c6000012200460042279d3920a95900804498114108a21d0a818409509002029223303990,
            0x1717f49e52fdec3d0ac6b7b18d6aab2eb85dab91b6679d5499ea9d991aacbf5f78e7207cd9fce329a68a69cb7672ffa8f68007dfb87aa,
        ],
    },
    1740: {
        'kind': 'plain',
        'n': 435,
        'multipliers': 112,
        'masks': [
            0x124835d14f32b65725eb5b0dda39363b4c26bcdf739f51e6e6c95fd21f6d1bce74f159689bf5f6aa7f1ed6bb7617f83db979f1d777ffe,
            0x7bdef7bdef7bdef7bdef7adef7bdef7bdef7fdef7bdcf7bdef7bdef7bdef7bdef3bdef7bfef7bdef7bdef7b5ef7bdef7bdef7bdef7bde,
            0x7bdef7f9ef7bfed7bdef7adfffbdf77bdef7bdff7bddf7ffefebdff7bf6f7bdef3fdff7bdff7ffee7fdef7b7ff7ffebfbdfff9dff7ffe,
            0x111070616043e0179122840700aa905022e86570c188074107a4054c989875023004c08bc9039323a44f0428191512b2057443e996,
        ],
    },
    1796: {
        'kind': 'joined',
        'u': 430,
        'v': 19,
        'multipliers': 42,
        'left': [
            0x3deff7fdfe3df369d976fdc3fadef76dc7e8fc371fe366fb7f5d83fffab69dcfecdbbfedf76cfcbe4fd37ef87ebfb7f8f9f62d8b64f9,
            0x1fd775dd7757d7f5fd7f5ed775fd7f5fd775dd7f5dd7f5dd775fd7f5dd7f5fd775fd775fd7f5dd775dd7f59d775dd775d57f5fd7f5dd,
            0x18c49d3f7a91580383e6516b905475c84de22e87bb4d2c61d9f52935a8323ce5b6910f45dc24f628eafb14facc1f1ff2b35081a36e72,
            0x27394a4285e62dde7699a73c4f2388b7181f53d8e438db1684a27cca57cde3384b66d0b229d903d5b52ccb4791e0680f468df67c9b07,
        ],
        'right': [
            0x1,
            0x1,
            0x30af3,
            0x30af3,
        ],
    },
    1804: {
        'kind': 'plain',
        'n': 451,
        'multipliers': 200,
        'masks': [
            0x100200404801002004208010020050080100200c0080100204400801002204008010030040080100a004008010420040080120200400800,
            0x100200404801002004208010020050080100200c0080100204400801002204008010030040080100a004008010420040080120200400800,
            0x7feffdffbfb7feffdffbff7feffdffaff7feffdff3ff7feffdfbbff7feffdffbff7feffdffbff7feffdffbff7fefbdffbff7feffdffbff7fe,
            0x7fffffffffbfffffffffffffffffffeffffffffff7fffffffffbffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffe,
        ],
    },
    1892: {
        'kind': 'plain',
        'n': 473,
        'multipliers': 210,
        'masks': [
            0x8ed1da3b4728ed1da3b47e8ed1da3b4668ed1da3b4568ed1da3b4368ed1da3b4f68ed1da3b5768ed1da3b6768ed1da3b0768ed1da3bc768ed1da3a,
            0x8e91d23a4748e91d23a47c8e91d23a4748e91d23a4748e91d23a4748e91d23a4f48e91d23a5748e91d23a6748e91d23a4748e91d23ac748e91d23a,
            0x1ffbff7feff9ffbff7feff5ffbff7fefedffbff7fefddffbff7fefbdffbff7fef7dffbff7feefdffbff7fedfdffbff7febfdffbff7fe7fdffbff7fe,
            0x1ffbff7feff9ffbff7feff5ffbff7fefedffbff7fefddffbff7fefbdffbff7fef7dffbff7feefdffbff7fedfdffbff7febfdffbff7fe7fdffbff7fe,
        ],
    },
    1948: {
        'kind': 'plain',
        'n': 487,
        'multipliers': 81,
        'masks': [
            0xf4c4a3ae4be84834489147f9d9a2b47048e6f29bc1bd428781da4b3ef68df45e7dce45116aa675cf535f5fd8492d45d906a38112ff02b668b725e2352,
            0xf4c4a3ae4be84834489147f9d9a2b47048e6f29bc1bd428781da4b3ef68df45e7dce45116aa675cf535f5fd8492d45d906a38112ff02b668b725e2352,
            0x153a01b024990ad0083183a99444c41614005053100519aa9375d0c0184904690030d04120aa4407c221018ed715088446001662cd348e02d8a22d8106,
            0x173e4bb8249f8ad1083183af94cce61614805f53940f99aa9375f4f1bd6917694270d05136aa660fd63505fed79798ccd60a3e73ef74ae06dbe22d8316,
        ],
    },
    1964: {
        'kind': 'plain',
        'n': 491,
        'multipliers': 49,
        'masks': [
            0x1008d0092c8cc19444d30c2acc4719d3a41901b42404c0f54a7001899844ff6d39994aaa32f42f025033e5454e55d1c0368307d328c81d4d200da3438a,
            0x7e7f725ffd3717e4ab34cf3cd3fd5642c57c68e3bdbfb3d0abb8ad67674b909d2e6e6b51dd50bcdfdbdc7163ea3426abfcb3cf32cd527e8ecbffa4efe7e,
            0x0,
            0x2611a00cf0048e0082250f189ee450081750802bb0450452a5a4a16ab3cd4c9d274ce858897ba0fa05d07040ca641c0844e1bf7166188486d2638a6caee,
        ],
    },
    2036: {
        'kind': 'plain',
        'n': 509,
        'multipliers': 127,
        'masks': [
            0x1394b37983c710f0aed03f17b7fd16bdc91932bac053b75586404472f349d16529a2e4b3d38880986abb7280d7532624ef5a2ffb7a3f02dd43c238f067b34a72,
            0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
            0x0,
            0x39400090140102022d02712a39904a1810920b8c0133205800040725341002108a2c4014008009802a84080101202048e12098a2806000c42c0385043b34002,
        ],
    },
    2108: {
        'kind': 'plain',
        'n': 527,
        'multipliers': 240,
        'masks': [
            0x121d07b6043a9f6c40751ad892ea3cb121547b224388f6d48759ed8d0ea1db131d4736247a8f4c48651ed090ee3db321d57b62c3a8b6c4a751fd8906a3df121f47b6,
            0x7ffffffefffffffdfffffffbfffffff7ffffffefffffffdfffffffbfffffff7ffffffefffffffdfffffffbfffffff7ffffffefffffffdfffffffbfffffff7ffffffe,
            0x7fffbffedfffeffdf7fffbfbfdfffef7ff7fffafffdfffcffff7ffbbfffdff7effff7effbfffddffeffff3fffbfff5fffeffef7fffbfdfdfffefbff7fffb7ffdfffe,
            0x7fffbffedfffeffdf7fffbfbfdfffef7ff7fffafffdfffcffff7ffbbfffdff7effff7effbfffddffeffff3fffbfff5fffeffef7fffbfdfdfffefbff7fffb7ffdfffe,
        ],
    },
    2164: {
        'kind': 'plain',
        'n': 541,
        'multipliers': 135,
        'masks': [
            0x24207084600401260008023421320100825880c1297420522000600012c800400200241502b201e62c0a044104c4400808992e23c4841e000139c2404232a041ac1822a,
            0x1534f0f719bd374d8dae735495e4dcaff5d274524108bcfa98b148f9fe017d43e394758e0f505fe0183b5cb9a830bbdf6d746d1402b13615b54c62939344d099c43c34d4,
            0x0,
            0x0,
        ],
    },
    2492: {
        'kind': 'plain',
        'n': 623,
        'multipliers': 264,
        'masks': [
            0x69d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e8,
            0x172e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972f5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cf972e5cb972e5cb972e5cbb72e5cb972e5cb972e5cb96,
            0x7efdfbf7efdfbf7efdfbf7afdfbf7efdfbf7efdfbf7eddfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdf3f7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7e,
            0x172e5cb972e5cb972e5cb932e5cb972e5cb972e5cb970e5cb972e5cb972e5cb972f5cb972e5cb972e5cb972e54b972e5cb972e5cb972e5cf972e5cb972e5cb972e5cbb72e5cb972e5cb972e5cb96,
        ],
    },
    2564: {
        'kind': 'joined',
        'u': 598,
        'v': 43,
        'multipliers': 66,
        'left': [
            0x17dfdbc1e7f3d179dff01a777c079fcf51b773d07dfdb15f777c96ddcb45b773c579ddf55f772c069fdb05b7f3c47dfcf1da7f2d179dcb51b7f7d06dddb55a7f7d56bfdb11f776d4f9dcb0,
            0x2ebfef2fbfffeaefdcbefff7afbef7fbafff7eebcbfefefaf7af2fbdffabef7cfaefdebabaffffbfffefebcffefbebffbe3fffffaefdfdafeffeebfbd6fabfffaeafdfefefef7beb6fdfff,
            0x17dffb41e7fbdb7bddf09a777c8fb7cf71b773faddfdb3dff7fe16fdcb4fb779c5f9ddfddff72e26bffb2f97fbc6fffcfb5a7f2f1fbde951bffff8efd5b77affff7e9fdb93f77efe79debb,
            0x2aaaaa2aaaaaaaaa88aaaaa6aaaaaaaabaaa2aaaaaaaabaaa2aa2aa8abaaaa2aaeaa8eabaaa2aaaabaaaaaaaaaaeeaaaab2aaaaaaaa8aabaaaaaaaaa8aabaabaaaea8aaabaaa2aae2a8aaa,
        ],
        'right': [
            0x7ffffffffff,
            0x4a77c5c11ac,
            0x35883a3ee53,
            0x35883a3ee53,
        ],
    },
    2652: {
        'kind': 'plain',
        'n': 663,
        'multipliers': 192,
        'masks': [
            0x4924d26925924924da4b249249a497492493492c926926925924924924b249249a49e492493492c934926925924926d24b249249a4d6492493492c9a4926925924934d24b249249a696492493492cd24926924,
            0x6db2db6db7db75b6db6fb6cb6fb6df6d96db6dfedb2db6db7dbe5b69b6fb6cb7db6df6d96db6fbedb2db6db7df65b6db6fb6cbedb6df6db6db7dbedb2db6db7fb65b6db6fb6cf6db6df6d96dbedbedb2db6db6,
            0x5b69b6fb6cb6c36df6d96da6d9edb2db4db7db25b69b6fb6cb6536db6d96da6cbedb2db4db7d965b69b6fb6cb2d36df6d96da65bedb2db4db7cb65b69b6fb6c96d36df6d96da2dbedb2db4db75b65b69b6fb6c,
            0x4402000000800480000100080010020010000006002000000800000000100080080020010000014002000000802400000100080400020010000084002000000810400000100082000020010000404002000,
        ],
    },
    2796: {
        'kind': 'plain',
        'n': 699,
        'multipliers': 116,
        'masks': [
            0x7b8e95fd8726ebe2853a0d7cbc9fe84894221acc45e72eb48eb487eaacd07191937548184799f0b06533f92f49fcca60d0f99e21812aec9898e0b3557e12d712d74e7a2335844291217f93d3eb05ca147d764e1bfa971de,
            0x4716a0278d9141d7ac5f283436017b76bdde533ba18d14b714b7815536f8e6e6c8ab7e7b8660f4f9acc06d0b603359f2f0661de7ed51367671f6caa81ed28ed28b185dcca7bbd6ede806c2c14fa35eb8289b1e40568e20,
            0x6986916d860269a2812804582c96c84894020884416526900cb48368a4906190936500184590d02024136926496c824040b09a21800a6c90986092516c12d300964a68221104029121369341a20148145964061b6896196,
            0x6986916d860269a2812804582c96c84894020884416526900cb48368a4d06190936500184590d02024136926496c824040b09a21800a6c909860b2516c12d300964a68221104029121369341a20148145964061b6896196,
        ],
    },
    2948: {
        'kind': 'plain',
        'n': 737,
        'multipliers': 330,
        'masks': [
            0x1ffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7fe,
            0x801000004004010020000000100280400000000000009000020000000000020000001002000008410020000080000008000800000004008110020040080000202000801002004000040000040080000000c0000100000000800,
            0xd630a06e89daf1941ace140d91375e329359c201aa25eb86526a385033447d68c84d270206e89fab1949ace1409d13f4e309319c280ba07ebc6526b38503744fc78ca49670a06e89faf1148acc140dd13e5e1293594281b827abc652,
            0x1ffbfffffffdfffff3fffffffbff7fffff7ffff7feffdffbffefefffffbff7feffddfbff7fffffffbfffbffffffbffffeffdf7bffffeffdffffffefffffffffffeffffdbfffffffffffff7faffdfffffffeffdff7ff7ffffdffbffffe,
        ],
    },
    3708: {
        'kind': 'plain',
        'n': 927,
        'multipliers': 306,
        'masks': [
            0x40201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040200,
            0x7fbfdffff7fffffeff7fbffffffffbfdfeff7fbfdfeffffffffeffffbfdffff7fbfdffff7fbfdffff7fffdffffffbffffffffffdffffffbfdffff7fffffeff7fffdfeff7fbfffeff7fffdffff7ffffffff7ffffffff7fffffeffffbfdfefffffffffffffffffeff7fbffffffffbfdffff7fffffe,
            0x0,
            0x1000040200000000201008000000000000000008040200008000001000000001000000001000040001008000201008040001008000001000040200000040000000000200000040001000040201000040201000040200008000000008040201008040200000000201008000001000040200,
        ],
    },
    3860: {
        'kind': 'plain',
        'n': 965,
        'multipliers': 192,
        'masks': [
            0x12f3b9e55382d3bcab5bdef5ade179def7a5af7396f71deb7bdeb7ade73bda97b8463b5cf79dcf78dae531a67954f59daf491ef68de77b94d79def51d6b7b0e31b9ef62c837b18f725897096f73dcd7b1af799275adcd7ade9238af3bde37b8ad6bded62cec791ce7ade323ce311d66339af7bcef7956b6a5e,
            0x16a4a558423084298ce651dce30ece128631d87232e5210b52b884e108c2b8eda1285312946d98429c85310c425bc5b9ec439c84fb2e42189ce3c84a51d42118535884613a421db4691943558669cd629384311843148e77885a908c61284a10a4a11c4258c42968421185e129421094ab08d2f8d56188c2c,
            0x12f3b9e55382d3bcab5bdef5ade179def7a5af7396f71deb6bdeb7ade73bda97b8463b5cf79dcf78dae531a67954f59da7491ef68de77b94d79def51d6b7b0e31b9ef62c837b18f721897096f73dcd7b1af799275adcd7ade9238af3bde37b8ad4bded62cec791ce7ade323ce311d66339af7bcef7956b6a5e,
            0x12f3b9e55382d3bcab5bdef5ade179def7a5af7396f71deb7bdeb7ade73bda97b8463b5cf79dcf78dae531a67954f59daf491ef68de77b94d79def51d6b7b0e31b9ef62c837b18f725897096f73dcd7b1af799275adcd7ade9238af3bde37b8ad6bded62cec791ce7ade323ce311d66339af7bcef7956b6a5e,
        ],
    },
}
