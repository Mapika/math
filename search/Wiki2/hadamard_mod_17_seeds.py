"""Seed certificates for the modulus-17 Hadamard induction.

This is the verbatim output of `hadamard_mod_17_search.py` (fixed generator
seed, default parameters).  Keys are matrix orders.  A set bit t in a mask means
that the cyclic sign word has -1 at position t.

kind 'plain':  four words on Z_n, order 4n, autocorrelation sums 0 modulo 17.
kind 'joined': words `left` on Z_u and `right` on Z_v, order 4(u+v).

`multipliers` is the size of the multiplier group fixing the (left) words; it is
recorded for provenance only.  `hadamard_mod_17_plan.py` checks every entry.
"""
SEEDS = {
    156: {
        'kind': 'plain',
        'n': 39,
        'multipliers': 12,
        'masks': [
            0x4920926924,
            0x7ffbfffffe,
            0x2492490492,
            0x2492492492,
        ],
    },
    236: {
        'kind': 'joined',
        'u': 58,
        'v': 1,
        'multipliers': 7,
        'left': [
            0x127790186ae5d8f,
            0x38896ee1c44b771,
            0x554d55d17b485d,
            0x2aaaaaaaaaaaaab,
        ],
        'right': [
            0x0,
            0x0,
            0x0,
            0x1,
        ],
    },
    260: {
        'kind': 'plain',
        'n': 65,
        'multipliers': 12,
        'masks': [
            0x6e1048c535a77a06,
            0x8ed0d3afd72c2dc4,
            0x6e00484531a75a06,
            0x708429486293d622,
        ],
    },
    268: {
        'kind': 'plain',
        'n': 67,
        'multipliers': 11,
        'masks': [
            0x36a4f11a053cfe646,
            0x7fffffffffffffffe,
            0x0,
            0x54c302d000b40c32a,
        ],
    },
    292: {
        'kind': 'plain',
        'n': 73,
        'multipliers': 9,
        'masks': [
            0x1a30280023100050316,
            0x4920c740690b89115e,
            0x0,
            0x10080002100010116,
        ],
    },
    324: {
        'kind': 'joined',
        'u': 80,
        'v': 1,
        'multipliers': 8,
        'left': [
            0xa9a2a16080a8e3a425c5,
            0xb195153154e581516101,
            0x1231ba19911330bb1891,
            0xa0c804e66fa08804e26f,
        ],
        'right': [
            0x0,
            0x0,
            0x1,
            0x1,
        ],
    },
    436: {
        'kind': 'plain',
        'n': 109,
        'multipliers': 27,
        'masks': [
            0x20202034a04800320480e6182aa,
            0x2504201060007c962140864444,
            0x0,
            0x0,
        ],
    },
    532: {
        'kind': 'plain',
        'n': 133,
        'multipliers': 54,
        'masks': [
            0x40810204081030408102044810284080,
            0x1a74e9d3a74e9d3a74e9d3a74e9d3a74e8,
            0x58b122c583162d58b142c58f162cd8b16,
            0x1fbf7afdfb77efdfbf7cfdfbf7efdfbf7e,
        ],
    },
    604: {
        'kind': 'plain',
        'n': 151,
        'multipliers': 25,
        'masks': [
            0x3f3fe7fbfff7dfef777db5eddffdffe2fffff6,
            0x7ffffffffffffffffffffffffffffffffffffe,
            0x77dffdbf56cebefdffd77bdfffbff7bfff8ffe,
            0x5bef1bfef97bffdffbffff7ea6fffdff7f7f3e,
        ],
    },
    668: {
        'kind': 'joined',
        'u': 154,
        'v': 13,
        'multipliers': 15,
        'left': [
            0xe08410a848e883c62098364ad8a982a9000469,
            0x2e22e9aaa6ae8abe7aababe6a78bba0abcaae6b,
            0x14c27b034cad1836e0718bc4873a1648f90966b,
            0x2bbbabeeaafe8febbfacaef3faabeb2bacbea3b,
        ],
        'right': [
            0x9e4,
            0x161a,
            0x9e4,
            0x161a,
        ],
    },
    876: {
        'kind': 'plain',
        'n': 219,
        'multipliers': 36,
        'masks': [
            0x33f830fca8cbc24657fd4641c8ebaa5590f0b310ff5087889d7727a,
            0x4931852e77ad310ba0422b3d32a48fa67b9f6debd3a6e83c27ae124,
            0x6880914096426104d32d245868060161a24b4cb2086426902890116,
            0x6880914096426104d36d245868060161a24b6cb2086426902890116,
        ],
    },
    932: {
        'kind': 'plain',
        'n': 233,
        'multipliers': 29,
        'masks': [
            0x5dfdbbbda7f3a7f8b30fffd6f75feff573d3c53feffbfddb7bdfddfffe,
            0x1fbe2ef527b6fddd75ff39e6fb9fdfd8bcdbfffd6b5ff1b7fe7f5fbfdfe,
            0x0,
            0x1000010080000110408140200040100014818008406100890116,
        ],
    },
    940: {
        'kind': 'plain',
        'n': 235,
        'multipliers': 92,
        'masks': [
            0x4210842108421084210842108421084210842108421084210842108420,
            0x7bdef7fdef7bfff7fdff7bdfffbfff7bfef7ffff7fdff7bfffffdfffffe,
            0x0,
            0x4210842108421084210842108421084210842108421084210842108420,
        ],
    },
    980: {
        'kind': 'plain',
        'n': 245,
        'multipliers': 84,
        'masks': [
            0x10000000000008100000000004000000400002000800000000,
            0x1ffffefffbf7ffffff7ffdfbffffffbffefdffffffdfff7effffffefffbf7e,
            0x483543cd8906a879b120d50f36241aa1e6c483543cd8906a879b120d50f36,
            0x1eb73ded7bdee79daf7adef7b5ef5bde77bdeb73cef7bdef79daf7bdcf7bde,
        ],
    },
    1076: {
        'kind': 'joined',
        'u': 268,
        'v': 1,
        'multipliers': 22,
        'left': [
            0xd2a6448654c441764446c3a578a48404e20ec8474c0644408c444e0ac0b2c705468,
            0xbfe2aabafebf9f32a3efa7e97ae983bbefaacfebbeabab298b9aaacab0bef35baae,
            0x3c400968b16a0f515630055d164c426a08e41431a2c0a86c500c8144245c254db87,
            0x67d15534595248f38575e52edd2f8555159f5541d5611967ce1597d4fe74af0114,
        ],
        'right': [
            0x0,
            0x1,
            0x1,
            0x1,
        ],
    },
    1212: {
        'kind': 'plain',
        'n': 303,
        'multipliers': 50,
        'masks': [
            0x23782492db64331f3462596093c0ac924db697439415c9a6b24568d249000261711675208348,
            0x5ecfffff6dbfdee9ef9fefbffe7f77fffb6dfafd6ffa7f7ddffbb7bfffffffdfaefbcbfffefe,
            0x0,
            0x1009209009209249249249241209048249241049208208049209240009249209248248249248,
        ],
    },
    1340: {
        'kind': 'plain',
        'n': 335,
        'multipliers': 66,
        'masks': [
            0x31ad6358d6b18d6b48c631ac6b18c6318f6b1ad6b1ac631ac675ad6b5ac6b1ad6b50c635ac6358d631ac,
            0x4210842108421085210842108421084230842108421084210c4210842108421084a1084210842108420,
            0x431084330ce310c663184231c47118c219c6230ce2198e3108e631c47118e7318c319c621986739c672,
            0x100001204a10043421000214050108009420204a0090a1000a421405010a5210890942009025294252,
        ],
    },
    1612: {
        'kind': 'plain',
        'n': 403,
        'multipliers': 180,
        'masks': [
            0x7ffffffefffffffdfffffffbfffffff7ffffffefffffffdfffffffbfffffff7ffffffefffffffdfffffffbfffffff7ffffffe,
            0x40021010008024002001400800408200100180040022010008044002001800800410200100280040024010008084002000,
            0x0,
            0x7ffbffdefffff7fdbfffffebff7ffbf7dfffffeffffffddfffff7fbfffdffe7ff7fffefffffffdfffbfffbfffff7f7ffffffe,
        ],
    },
    1892: {
        'kind': 'plain',
        'n': 473,
        'multipliers': 210,
        'masks': [
            0x400000000008000000000100000000002000000000040000000000800000000010000000000200000000004000000000080000000000,
            0xd620e8fb94dac41d1f729b5883a3ee536b10747dca6d620e8fb94dac41d1f729b5883a3ee536b10747dca6d620e8fb94dac41d1f729b5883a3ee52,
            0x1ffbff7feff9ffbff7feff5ffbff7fefedffbff7fefddffbff7fefbdffbff7fef7dffbff7feefdffbff7fedfdffbff7febfdffbff7fe7fdffbff7fe,
            0xd660e8fb94bac41d9f729358c3abef526b1474fdda4f624e8fb949ac45d1f73937887a3ee526b10747dcb4d620e8fb959ae41d1ff2935a83e3ee52,
        ],
    },
    2156: {
        'kind': 'plain',
        'n': 539,
        'multipliers': 210,
        'masks': [
            0x1020008400041812000000020428002080110004001001008106008810004081080400202440000200005020410120040810200280000c091020400002140800600800,
            0x7eedfdf7fff7bf7effffff7fcfbf7fbdffffefffbbfe7ffff5efdfff7fffdbf3efffaffffdfbfffedfdffefd7bffefffff76fcfff7fbffbf7efffbbff7dfbf5ffdffffe,
            0x0,
            0x7eedfdf7bff7be7edffbff7fcfbd7fbdf7feefdfbbfe7feff5ef9ff77effdbf3ef7faffdfdbbf7fedfdffafd7befedffbf76fcffd7fbff3f6efdfbbff7debf5ff9ff7fe,
        ],
    },
    2164: {
        'kind': 'plain',
        'n': 541,
        'multipliers': 45,
        'masks': [
            0x11fcfa053beeba2c3f664b9d40f8d76f7e7b13b1e9679d4bd89df9b5977b7dd3537abf0cb796f7f39d52bfecbb1b781d30307906758dee5ff78c62c1e3dfd4dae912b1c6,
            0x1b7dff2dbbac36cfbfb747d5fcf6df3ffe7b18bed5f7fd7bbff3edbbf7ad7fef5f75ffff575277f79cf7fdeefff97dbd73fbfd7ff4ff6e7ffdef67dbebeff3b9dbd4fcce,
            0x20005080000000200000000000200100000080c109040002200040000040004000000414000000400800000004004000089806000400020000304000020220012c00008,
            0x1ac3470cc642f8b260518c2b6a9ba45b18278b0d3e97c6076fcf568613ff923e0c3b0371f0afa53e63c4a24674ce7c20828bb3efbd4ac3e0aa339d2d0c332f763ad3cbaa,
        ],
    },
    2300: {
        'kind': 'plain',
        'n': 575,
        'multipliers': 220,
        'masks': [
            0x30bf3550a08bb9ae66ff2b7d386d2617c7a21601f335c49de5eb860de4d2f8f54a803ee2b89bfead74e0b49a4f9ea95847dcd3327fd7be1c379349f3512b08b98a666efaf7d302f2,
            0x7bfff7bdeffbdfffffef7bfff7fdff7bdff7bdeffbfef7bdef7bdeffbffffbdfffbdeffbfef7ffef7bfef7fdeffffeffffff7bfeffbfff7fdffffdef7bfff7bdef7bfefffdff7bfe,
            0x30bf3410a08999ae62ef2b75306d2613c7821401b334c41de56a860da4d2f8d14a8026e2b883fead50e0b4984f9e285846dc53307f97ba1c179349e3412b00998a622efaf55302f2,
            0x7bfff7bdeffbdfffffef7bfff7fdef7bdff7bdeffbfef7bdef7bdeffbdfffbdfffbdeffbfef7ffef7bfef7bdeffffeffffff7bfeffbfff7fdff7fdef7bfff7bdef7bfefffdff7bfe,
        ],
    },
    2564: {
        'kind': 'joined',
        'u': 622,
        'v': 19,
        'multipliers': 31,
        'left': [
            0x23fef4426a30a8e2b13f2cfa24746aef1184d1a4dae82ca8ca6acdd2e1becb1bee270698cb04b847ede884922b41c36a7a5af448e8cfce232aa309b9e0589396ff9aafca7c9e27aaee8c20a2a9eb,
            0x3cab833d15e6ff17c862d8ad512b3332c4fa8c538f3fd9763e34300832411c66103873c5be0104b82abdfbcd96ae189f818e03b5159813f45e765e62852f0e4b82eddabd21e1785f9b72d4c9fc96,
            0x35f7d57d7651f554d575dd7d55757e7f55ed5577d965dd975f6175dd77d5d95f6f65175d655559757ffdf79bddd557d7555d577555c747757d771d7ff57ed555fdfcd5f474fd6d297fd5c5fd5d4d,
            0x28b6c3280186a20189209c2c012a633290fa09169c378c422a74644822404c22103c6205700004a86ab8abcc80aa1986c08c02a4009416e508624b32803b080cc0adc0a121a13c5d0b36d4884814,
        ],
        'right': [
            0x1,
            0x1,
            0x4f50c,
            0x30af3,
        ],
    },
    2572: {
        'kind': 'plain',
        'n': 643,
        'multipliers': 107,
        'masks': [
            0x30160005100002004ca4401002808a40402004403600a190028061401100021450002c06200012008408841909008130800040000484110504200a1800200008604c280080346000d02000020800,
            0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
            0x348828128014a000119480000118018580000004200808008080000000001000320a001a80180801a24200000020000034403408223ea42020020008b0441c0ca00000011044200011040011003018652,
            0x61400104008b0004a090000206402204841010a1010061400a0019088224401400204080481900400840a60104203010000614081020008802c100110408000a510300800c0042822004c034000080,
        ],
    },
}
