import Mathlib

/-! STATUS: PARTIAL

Scalar certificate for the common quadratic metric used for Chen–Lin, Problem 6.2
(https://arxiv.org/abs/2609.14655). The seven rational functions below are the
metric pivot and the three trailing principal minors for each transition.
Their reduced numerators are positive on the closed parameter rectangle. The
two larger minors have the displayed factors of the variance parameter. At the
spectral constant the two resulting quadratic-form estimates hold for every
real triple, by an explicit completion of squares.

The companion tournament_flip_exact.py verifies positivity by a bivariate
Bernstein transformation. Here positive and negative monomials are first bounded
at opposite endpoints of the narrow spectral interval. Exact univariate
Bernstein expansions then certify the remaining variance polynomials.
The literature check for this problem is recorded in TARGETS.md (28 November 2026).
-/

namespace TournamentFlipMetric

noncomputable section

def metricH (a d : ℝ) := (1 - (2 / (1 + a)) * d) / a
def metricG (a d : ℝ) := (1 - d - d ^ 2) / a

def straightRate (a d : ℝ) :=
  let z := (2 / (1 + a)) * d
  1 - z + z ^ 2 / 2 - z ^ 3 / 6

def flipRate (a d : ℝ) :=
  let z := (2 / (1 - a)) * d
  1 + z + z ^ 2 / 2

def metricPivot (a d : ℝ) := metricH a d - (metricG a d) ^ 2 * d

def minorOne (a d l : ℝ) := l * metricH a d - a

def minorTwo (a d t l : ℝ) :=
  let y := l - metricH a d * (a - d)
  let k := t * metricG a d * d
  y * minorOne a d l - k ^ 2 * (a - d)

def minorThree (a d t l : ℝ) :=
  let h := metricH a d
  let g := metricG a d
  let x := l - 1 + (2*g - h)*d
  let y := l - h*(a-d)
  let v := minorOne a d l
  let j := g - h
  let k := -l*g - t + t*g*d
  let z := t*g*d
  x*y*v + 2*j*k*z*d*(a-d) - x*z^2*(a-d) - y*k^2*d - v*j^2*d*(a-d)

/-- The displayed power of the variance times a strictly positive real cofactor. -/
def PositiveFactor (value d : ℝ) (order : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ value = d ^ order * c

private abbrev lo : ℝ := 4052 / 10000
private abbrev hi : ℝ := 4054 / 10000

set_option maxHeartbeats 2000000


private def metricPositive (a d : ℝ) : ℝ :=
    a^2 + a +
    2*a*d^2 + 2*d^2 +
    a*d^3 + d^3

private def metricNegative (a d : ℝ) : ℝ :=
    3*a*d + d +
    2*a*d^4 + 2*d^4 +
    a*d^5 + d^5

private theorem metricNumerator {a d : ℝ} (hlo : lo ≤ a) (hhi : a ≤ hi)
    (hd : 0 ≤ d) (hu : d ≤ 1 / 3) : 0 < metricPositive a d - metricNegative a d := by
  have ha : 0 ≤ a := le_trans (by norm_num [lo] : 0 ≤ lo) hlo
  have hm : 0 ≤ 1 - 3*d := by linarith
  have hp : metricPositive lo d ≤ metricPositive a d := by
    unfold metricPositive
    gcongr
  have hn : metricNegative a d ≤ metricNegative hi d := by
    unfold metricNegative
    gcongr
  have hid : metricPositive lo d - metricNegative hi d =
      1/100000 + (
      7117213*(1-3*d)^5 +
      79055695*d^1*(1-3*d)^4 +
      343249170*d^2*(1-3*d)^3 +
      759447510*d^3*(1-3*d)^2 +
      909366265*d^4*(1-3*d)^1 +
      469202759*d^5) / 12500000 := by
    unfold metricPositive metricNegative lo hi
    ring
  have hpos : 0 < metricPositive lo d - metricNegative hi d := by
    rw [hid]
    positivity
  linarith only [hp, hn, hpos]

theorem metricFactor {a d : ℝ} (hlo : 4052/10000 ≤ a) (hhi : a ≤ 4054/10000)
    (hd : 0 ≤ d) (hu : d ≤ 1/3) :
    PositiveFactor (metricPivot a d) d 0 := by
  have hz : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4052/10000) hlo
  have hplus : 0 < 1 + a := by positivity
  have hminus : 0 < 1 - a := by linarith
  refine ⟨(metricPositive a d - metricNegative a d) / (a^2*(1+a)), ?_, ?_⟩
  · exact div_pos (metricNumerator hlo hhi hd hu) (by positivity)
  · unfold metricPositive metricNegative metricPivot metricH metricG

    field_simp [ne_of_gt hz, ne_of_gt hplus, ne_of_gt hminus]
    ring

#print axioms metricFactor

private def straightOnePositive (a d : ℝ) : ℝ :=
    15*a^2 + 12*a + 3 +
    18*a^2*d^2 + 36*a*d^2 + 18*d^2 +
    8*d^4

private def straightOneNegative (a d : ℝ) : ℝ :=
    3*a^6 + 12*a^5 + 15*a^4 +
    12*a^3*d + 36*a^2*d + 36*a*d + 12*d +
    16*a*d^3 + 16*d^3

private theorem straightOneNumerator {a d : ℝ} (hlo : lo ≤ a) (hhi : a ≤ hi)
    (hd : 0 ≤ d) (hu : d ≤ 1 / 3) : 0 < straightOnePositive a d - straightOneNegative a d := by
  have ha : 0 ≤ a := le_trans (by norm_num [lo] : 0 ≤ lo) hlo
  have hm : 0 ≤ 1 - 3*d := by linarith
  have hp : straightOnePositive lo d ≤ straightOnePositive a d := by
    unfold straightOnePositive
    gcongr
  have hn : straightOneNegative a d ≤ straightOneNegative hi d := by
    unfold straightOneNegative
    gcongr
  have hid : straightOnePositive lo d - straightOneNegative hi d =
      1/100000 + (
      152739327818766987666533*(1-3*d)^4 +
      1312395440800703851998396*d^1*(1-3*d)^3 +
      4118987869992917333992782*d^2*(1-3*d)^2 +
      5423747722765334667985564*d^3*(1-3*d)^1 +
      2388143686658626000989173*d^4) / 15625000000000000000000 := by
    unfold straightOnePositive straightOneNegative lo hi
    ring
  have hpos : 0 < straightOnePositive lo d - straightOneNegative hi d := by
    rw [hid]
    positivity
  linarith only [hp, hn, hpos]

theorem straightOneFactor {a d : ℝ} (hlo : 4052/10000 ≤ a) (hhi : a ≤ 4054/10000)
    (hd : 0 ≤ d) (hu : d ≤ 1/3) :
    PositiveFactor (minorOne a d (straightRate a d)) d 0 := by
  have hz : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4052/10000) hlo
  have hplus : 0 < 1 + a := by positivity
  have hminus : 0 < 1 - a := by linarith
  refine ⟨(straightOnePositive a d - straightOneNegative a d) / (3*a*(1+a)^4), ?_, ?_⟩
  · exact div_pos (straightOneNumerator hlo hhi hd hu) (by positivity)
  · unfold straightOnePositive straightOneNegative minorOne straightRate metricH
    dsimp only
    field_simp [ne_of_gt hz, ne_of_gt hplus, ne_of_gt hminus]
    ring

#print axioms straightOneFactor

private def straightTwoPositive (a d : ℝ) : ℝ :=
    126*a^4 + 252*a^3 + 180*a^2 + 63*a + 9 +
    18*a^8*d^2 + 147*a^7*d^2 + 489*a^6*d^2 + 933*a^5*d^2 + 1287*a^4*d^2 + 1461*a^3*d^2 + 1239*a^2*d^2 + 627*a*d^2 + 135*d^2 +
    9*a^8*d^3 + 45*a^7*d^3 + 63*a^6*d^3 +
    111*a*d^4 + 111*d^4 +
    63*a^5*d^5 + 315*a^4*d^5 + 441*a^3*d^5 + 379*a^2*d^5 + 133*a*d^5 +
    9*a^7*d^6 + 63*a^6*d^6 + 189*a^5*d^6 + 315*a^4*d^6 + 315*a^3*d^6 + 189*a^2*d^6 + 31*a*d^6 + 9*d^6

private def straightTwoNegative (a d : ℝ) : ℝ :=
    9*a^9 + 63*a^8 + 180*a^7 + 252*a^6 + 126*a^5 +
    9*a^8*d + 45*a^7*d + 135*a^6*d + 369*a^5*d + 765*a^4*d + 999*a^3*d + 765*a^2*d + 315*a*d + 54*d +
    63*a^5*d^3 + 315*a^4*d^3 + 597*a^3*d^3 + 783*a^2*d^3 + 585*a*d^3 + 174*d^3 +
    18*a^8*d^4 + 135*a^7*d^4 + 441*a^6*d^4 + 819*a^5*d^4 + 945*a^4*d^4 + 741*a^3*d^4 + 291*a^2*d^4 +
    9*a^8*d^5 + 45*a^7*d^5 + 63*a^6*d^5 + 30*d^5

private theorem straightTwoNumerator {a d : ℝ} (hlo : lo ≤ a) (hhi : a ≤ hi)
    (hd : 0 ≤ d) (hu : d ≤ 1 / 3) : 0 < straightTwoPositive a d - straightTwoNegative a d := by
  have ha : 0 ≤ a := le_trans (by norm_num [lo] : 0 ≤ lo) hlo
  have hm : 0 ≤ 1 - 3*d := by linarith
  have hp : straightTwoPositive lo d ≤ straightTwoPositive a d := by
    unfold straightTwoPositive
    gcongr
  have hn : straightTwoNegative a d ≤ straightTwoNegative hi d := by
    unfold straightTwoNegative
    gcongr
  have hid : straightTwoPositive lo d - straightTwoNegative hi d =
      1/100000 + (
      158929968570002184215947281013198117*(1-3*d)^6 +
      2080701922522339842586276884560921106*d^1*(1-3*d)^5 +
      11194461404761373750134799097683910795*d^2*(1-3*d)^4 +
      31743224738528664963029042341476933180*d^3*(1-3*d)^3 +
      49920827162917948064147067373045912155*d^4*(1-3*d)^2 +
      40738057365156236740237062864653804586*d^5*(1-3*d)^1 +
      13157885787557461880474701323311027293*d^6) / 1953125000000000000000000000000000 := by
    unfold straightTwoPositive straightTwoNegative lo hi
    ring
  have hpos : 0 < straightTwoPositive lo d - straightTwoNegative hi d := by
    rw [hid]
    positivity
  linarith only [hp, hn, hpos]

theorem straightTwoFactor {a d : ℝ} (hlo : 4052/10000 ≤ a) (hhi : a ≤ 4054/10000)
    (hd : 0 ≤ d) (hu : d ≤ 1/3) :
    PositiveFactor (minorTwo a d (-1) (straightRate a d)) d 1 := by
  have hz : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4052/10000) hlo
  have hplus : 0 < 1 + a := by positivity
  have hminus : 0 < 1 - a := by linarith
  refine ⟨(straightTwoPositive a d - straightTwoNegative a d) / (9*a^2*(1+a)^7), ?_, ?_⟩
  · exact div_pos (straightTwoNumerator hlo hhi hd hu) (by positivity)
  · unfold straightTwoPositive straightTwoNegative minorTwo minorOne straightRate metricH metricG
    dsimp only
    field_simp [ne_of_gt hz, ne_of_gt hplus, ne_of_gt hminus]
    ring

#print axioms straightTwoFactor

private def straightThreePositive (a d : ℝ) : ℝ :=
    27*a^13 + 270*a^12 + 1161*a^11 + 2646*a^10 + 2970*a^9 + 108*a^8 + 1350*a^4 + 1701*a^3 + 702*a^2 + 108*a +
    54*a^13*d + 459*a^12*d + 1728*a^11*d + 3951*a^10*d + 6732*a^9*d + 10062*a^8*d + 12564*a^7*d + 9306*a^6*d +
    27*a^13*d^2 + 108*a^12*d^2 + 3870*a^7*d^2 + 16740*a^6*d^2 + 31671*a^5*d^2 + 40860*a^4*d^2 + 35433*a^3*d^2 + 18972*a^2*d^2 + 5490*a*d^2 + 630*d^2 +
    6810*a^5*d^4 + 10224*a^4*d^4 + 13551*a^3*d^4 + 13848*a^2*d^4 + 7335*a*d^4 + 1422*d^4 +
    1314*a^9*d^5 + 8388*a^8*d^5 + 24048*a^7*d^5 + 42456*a^6*d^5 + 51960*a^5*d^5 + 48432*a^4*d^5 + 33366*a^3*d^5 + 13140*a^2*d^5 + 1302*a*d^5 +
    162*a^10*d^6 + 900*a^9*d^6 + 1638*a^8*d^6 +
    3228*a^4*d^7 + 5616*a^3*d^7 + 6396*a^2*d^7 + 3904*a*d^7 + 900*d^7 +
    180*a^8*d^8 + 1152*a^7*d^8 + 3312*a^6*d^8 + 5040*a^5*d^8 + 4896*a^4*d^8 + 4128*a^3*d^8 + 2464*a^2*d^8 + 304*a*d^8 +
    128*a*d^10 + 96*d^10 +
    64*a^2*d^11 + 64*a*d^11

private def straightThreeNegative (a d : ℝ) : ℝ :=
    4158*a^7 + 5076*a^6 + 1809*a^5 +
    1422*a^5*d + 11133*a^4*d + 11412*a^3*d + 5625*a^2*d + 1332*a*d + 108*d +
    135*a^11*d^2 + 1584*a^10*d^2 + 3780*a^9*d^2 + 3150*a^8*d^2 +
    81*a^12*d^3 + 702*a^11*d^3 + 3069*a^10*d^3 + 9396*a^9*d^3 + 22134*a^8*d^3 + 40800*a^7*d^3 + 58218*a^6*d^3 + 65700*a^5*d^3 + 62589*a^4*d^3 + 50226*a^3*d^3 + 29337*a^2*d^3 + 10008*a*d^3 + 1404*d^3 +
    81*a^11*d^4 + 756*a^10*d^4 + 2961*a^9*d^4 + 6030*a^8*d^4 + 6030*a^7*d^4 + 84*a^6*d^4 +
    54*a^11*d^5 + 108*a^10*d^5 + 372*d^5 +
    1116*a^7*d^6 + 10608*a^6*d^6 + 22548*a^5*d^6 + 28848*a^4*d^6 + 27220*a^3*d^6 + 17554*a^2*d^6 + 5952*a*d^6 + 726*d^6 +
    216*a^9*d^7 + 1296*a^8*d^7 + 3312*a^7*d^7 + 3852*a^6*d^7 + 744*a^5*d^7 +
    228*d^8 +
    72*a^7*d^9 + 504*a^6*d^9 + 1608*a^5*d^9 + 2616*a^4*d^9 + 2952*a^3*d^9 + 2680*a^2*d^9 + 1384*a*d^9 + 216*d^9 +
    192*a^3*d^10 + 160*a^2*d^10

private theorem straightThreeNumerator {a d : ℝ} (hlo : lo ≤ a) (hhi : a ≤ hi)
    (hd : 0 ≤ d) (hu : d ≤ 1 / 3) : 0 < straightThreePositive a d - straightThreeNegative a d := by
  have ha : 0 ≤ a := le_trans (by norm_num [lo] : 0 ≤ lo) hlo
  have hm : 0 ≤ 1 - 3*d := by linarith
  have hp : straightThreePositive lo d ≤ straightThreePositive a d := by
    unfold straightThreePositive
    gcongr
  have hn : straightThreeNegative a d ≤ straightThreeNegative hi d := by
    unfold straightThreeNegative
    gcongr
  have hid : straightThreePositive lo d - straightThreeNegative hi d =
      1/100000 + (
      39685657051539618923237555908063423025686268754944*(1-3*d)^11 +
      916635636299442689384292711495138419450174706263040*d^1*(1-3*d)^10 +
      9357912810368549191424902361935658919946936107003864*d^2*(1-3*d)^9 +
      55724845146790260139389844606389076116124220924098023*d^3*(1-3*d)^8 +
      215740243620239698517557569483200620189446914972322096*d^4*(1-3*d)^7 +
      576021904821097902840883372970765492853619682232808476*d^5*(1-3*d)^6 +
      1106286114160438764578988481123533875939501848172339344*d^6*(1-3*d)^5 +
      1580957537240975456816272847143717394477328595930684802*d^7*(1-3*d)^4 +
      1696193831667987834795439997865131222095014538454658864*d^8*(1-3*d)^3 +
      1288774648724014340251797096147495635514379321268012428*d^9*(1-3*d)^2 +
      580950303544933685032913229685052953863406050208349112*d^10*(1-3*d)^1 +
      99893735182667778001217347365704895235593461888503407*d^11) / 152587890625000000000000000000000000000000000000 := by
    unfold straightThreePositive straightThreeNegative lo hi
    ring
  have hpos : 0 < straightThreePositive lo d - straightThreeNegative hi d := by
    rw [hid]
    positivity
  linarith only [hp, hn, hpos]

theorem straightThreeFactor {a d : ℝ} (hlo : 4052/10000 ≤ a) (hhi : a ≤ 4054/10000)
    (hd : 0 ≤ d) (hu : d ≤ 1/3) :
    PositiveFactor (minorThree a d (-1) (straightRate a d)) d 3 := by
  have hz : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4052/10000) hlo
  have hplus : 0 < 1 + a := by positivity
  have hminus : 0 < 1 - a := by linarith
  refine ⟨(straightThreePositive a d - straightThreeNegative a d) / (27*a^3*(1+a)^10), ?_, ?_⟩
  · exact div_pos (straightThreeNumerator hlo hhi hd hu) (by positivity)
  · unfold straightThreePositive straightThreeNegative minorThree minorOne straightRate metricH metricG
    dsimp only
    field_simp [ne_of_gt hz, ne_of_gt hplus, ne_of_gt hminus]
    ring

#print axioms straightThreeFactor

private def flipOnePositive (a d : ℝ) : ℝ :=
    a^4 + 2*a^3 + 1 +
    4*a*d +
    6*a*d^2

private def flipOneNegative (a d : ℝ) : ℝ :=
    a^5 + 2*a^2 + a +
    4*a^2*d +
    2*d^2 +
    4*d^3

private theorem flipOneNumerator {a d : ℝ} (hlo : lo ≤ a) (hhi : a ≤ hi)
    (hd : 0 ≤ d) (hu : d ≤ 1 / 3) : 0 < flipOnePositive a d - flipOneNegative a d := by
  have ha : 0 ≤ a := le_trans (by norm_num [lo] : 0 ≤ lo) hlo
  have hm : 0 ≤ 1 - 3*d := by linarith
  have hp : flipOnePositive lo d ≤ flipOnePositive a d := by
    unfold flipOnePositive
    gcongr
  have hn : flipOneNegative a d ≤ flipOneNegative hi d := by
    unfold flipOneNegative
    gcongr
  have hid : flipOnePositive lo d - flipOneNegative hi d =
      1/100000 + (
      1296737891476121093*(1-3*d)^3 +
      14681276523285089837*d^1*(1-3*d)^2 +
      54423236069855269511*d^2*(1-3*d)^1 +
      53650142569855269511*d^3) / 3125000000000000000 := by
    unfold flipOnePositive flipOneNegative lo hi
    ring
  have hpos : 0 < flipOnePositive lo d - flipOneNegative hi d := by
    rw [hid]
    positivity
  linarith only [hp, hn, hpos]

theorem flipOneFactor {a d : ℝ} (hlo : 4052/10000 ≤ a) (hhi : a ≤ 4054/10000)
    (hd : 0 ≤ d) (hu : d ≤ 1/3) :
    PositiveFactor (minorOne a d (flipRate a d)) d 0 := by
  have hz : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4052/10000) hlo
  have hplus : 0 < 1 + a := by positivity
  have hminus : 0 < 1 - a := by linarith
  refine ⟨(flipOnePositive a d - flipOneNegative a d) / (a*(1-a)^2*(1+a)), ?_, ?_⟩
  · exact div_pos (flipOneNumerator hlo hhi hd hu) (by positivity)
  · unfold flipOnePositive flipOneNegative minorOne flipRate metricH
    dsimp only
    field_simp [ne_of_gt hz, ne_of_gt hplus, ne_of_gt hminus]
    ring

#print axioms flipOneFactor

private def flipTwoPositive (a d : ℝ) : ℝ :=
    6*a^7 + 16*a^4 + 2*a^3 + 2*a + 1 +
    5*a^5*d + 30*a^4*d + 8*a^2*d + 11*a*d +
    2*a^7*d^2 + 13*a^4*d^2 + 55*a^2*d^2 +
    a^7*d^3 + 3*a^5*d^3 + 6*a^4*d^3 + 56*a^2*d^3 +
    3*a^6*d^4 + 4*a^5*d^4 + 5*a^2*d^4 + 7*d^4 +
    4*a^6*d^5 + 9*a^3*d^5 + 2*d^5 +
    a^6*d^6 + 4*a^3*d^6 + d^6

private def flipTwoNegative (a d : ℝ) : ℝ :=
    a^8 + 6*a^6 + 10*a^5 + 10*a^2 +
    a^7*d + 4*a^6*d + 47*a^3*d + 2*d +
    3*a^6*d^2 + 4*a^5*d^2 + 54*a^3*d^2 + 8*a*d^2 + d^2 +
    4*a^6*d^3 + 13*a^3*d^3 + 31*a*d^3 + 2*d^3 +
    2*a^7*d^4 + 7*a^4*d^4 + 2*a^3*d^4 + 24*a*d^4 +
    a^7*d^5 + 3*a^5*d^5 + 6*a^4*d^5 + 5*a*d^5 +
    2*a^5*d^6 + a^4*d^6 + a^2*d^6 + 2*a*d^6

private theorem flipTwoNumerator {a d : ℝ} (hlo : lo ≤ a) (hhi : a ≤ hi)
    (hd : 0 ≤ d) (hu : d ≤ 1 / 3) : 0 < flipTwoPositive a d - flipTwoNegative a d := by
  have ha : 0 ≤ a := le_trans (by norm_num [lo] : 0 ≤ lo) hlo
  have hm : 0 ≤ 1 - 3*d := by linarith
  have hp : flipTwoPositive lo d ≤ flipTwoPositive a d := by
    unfold flipTwoPositive
    gcongr
  have hn : flipTwoNegative a d ≤ flipTwoNegative hi d := by
    unfold flipTwoNegative
    gcongr
  have hid : flipTwoPositive lo d - flipTwoNegative hi d =
      1/100000 + (
      236393963051803884598026495519*(1-3*d)^6 +
      4834388650537296239639580904342*d^1*(1-3*d)^5 +
      41183166621222948631890203430065*d^2*(1-3*d)^4 +
      184388367097356395025788938230260*d^3*(1-3*d)^3 +
      452819943187232776520845318935585*d^4*(1-3*d)^2 +
      573104154296046017452781520036702*d^5*(1-3*d)^1 +
      289103913922563540328332788593351*d^6) / 390625000000000000000000000000 := by
    unfold flipTwoPositive flipTwoNegative lo hi
    ring
  have hpos : 0 < flipTwoPositive lo d - flipTwoNegative hi d := by
    rw [hid]
    positivity
  linarith only [hp, hn, hpos]

theorem flipTwoFactor {a d : ℝ} (hlo : 4052/10000 ≤ a) (hhi : a ≤ 4054/10000)
    (hd : 0 ≤ d) (hu : d ≤ 1/3) :
    PositiveFactor (minorTwo a d 1 (flipRate a d)) d 1 := by
  have hz : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4052/10000) hlo
  have hplus : 0 < 1 + a := by positivity
  have hminus : 0 < 1 - a := by linarith
  refine ⟨(flipTwoPositive a d - flipTwoNegative a d) / (a^2*(1-a)^4*(1+a)^2), ?_, ?_⟩
  · exact div_pos (flipTwoNumerator hlo hhi hd hu) (by positivity)
  · unfold flipTwoPositive flipTwoNegative minorTwo minorOne flipRate metricH metricG
    dsimp only
    field_simp [ne_of_gt hz, ne_of_gt hplus, ne_of_gt hminus]
    ring

#print axioms flipTwoFactor

private def flipThreePositive (a d : ℝ) : ℝ :=
    a^11 + 2*a^9 + 10*a^8 + 50*a^5 + 26*a^2 +
    2*a^11*d + 16*a^9*d + 8*a^8*d + 30*a^6*d + 24*a^5*d + 62*a^3*d + 29*a^2*d +
    a^11*d^2 + 26*a^9*d^2 + 10*a^8*d^2 + 64*a^6*d^2 + 161*a^3*d^2 + 2*a*d^2 + 2*d^2 +
    20*a^9*d^3 + 170*a^6*d^3 + 52*a^3*d^3 + 60*a*d^3 +
    9*a^9*d^4 + 48*a^7*d^4 + 92*a^6*d^4 + 20*a^2*d^4 + 65*a*d^4 +
    2*a^9*d^5 + 88*a^7*d^5 + 20*a^4*d^5 + 80*a^3*d^5 + 116*a^2*d^5 +
    44*a^7*d^6 + 8*a^5*d^6 + 96*a^4*d^6 + 60*a^3*d^6 + 8*a^2*d^6 + 6*d^6 +
    8*a^7*d^7 + 32*a^5*d^7 + 44*a^4*d^7 + 12*d^7 +
    8*a^5*d^8 + 4*a^4*d^8 + 4*d^8

private def flipThreeNegative (a d : ℝ) : ℝ :=
    4*a^10 + 16*a^7 + 14*a^6 + 18*a^4 + 33*a^3 + 4*a +
    11*a^10*d + 24*a^7*d + 120*a^4*d + 16*a*d +
    10*a^10*d^2 + 106*a^7*d^2 + 20*a^5*d^2 + 44*a^4*d^2 + 86*a^2*d^2 +
    3*a^10*d^3 + 24*a^8*d^3 + 76*a^7*d^3 + 8*a^5*d^3 + 8*a^4*d^3 + 151*a^2*d^3 +
    46*a^8*d^4 + 106*a^5*d^4 + 92*a^4*d^4 + 48*a^3*d^4 + 6*d^4 +
    28*a^8*d^5 + 68*a^6*d^5 + 96*a^5*d^5 + 42*a*d^5 + 8*d^5 +
    6*a^8*d^6 + 88*a^6*d^6 + 96*a*d^6 +
    32*a^6*d^7 + 24*a^3*d^7 + 56*a^2*d^7 + 48*a*d^7 +
    4*a^6*d^8 + 16*a^3*d^8 + 20*a^2*d^8 + 8*a*d^8

private theorem flipThreeNumerator {a d : ℝ} (hlo : lo ≤ a) (hhi : a ≤ hi)
    (hd : 0 ≤ d) (hu : d ≤ 1 / 3) : 0 < flipThreePositive a d - flipThreeNegative a d := by
  have ha : 0 ≤ a := le_trans (by norm_num [lo] : 0 ≤ lo) hlo
  have hm : 0 ≤ 1 - 3*d := by linarith
  have hp : flipThreePositive lo d ≤ flipThreePositive a d := by
    unfold flipThreePositive
    gcongr
  have hn : flipThreeNegative a d ≤ flipThreeNegative hi d := by
    unfold flipThreeNegative
    gcongr
  have hid : flipThreePositive lo d - flipThreeNegative hi d =
      1/100000 + (
      2594018358413455569427340518781961034972*(1-3*d)^8 +
      59324111002151538008256435718195396942397*d^1*(1-3*d)^7 +
      580433295714727391270498493449809936078615*d^2*(1-3*d)^6 +
      3177563538518051161479697429477137722212826*d^3*(1-3*d)^5 +
      10763385507651455588285006703820507954853290*d^4*(1-3*d)^4 +
      23721287709645370634417417666154397473740721*d^5*(1-3*d)^3 +
      34612170558219204862268866238418888564738051*d^6*(1-3*d)^2 +
      31553541112413290026267956075199647698828520*d^7*(1-3*d)^1 +
      13505307496639966713385159404034443320703408*d^8) / 6103515625000000000000000000000000000000 := by
    unfold flipThreePositive flipThreeNegative lo hi
    ring
  have hpos : 0 < flipThreePositive lo d - flipThreeNegative hi d := by
    rw [hid]
    positivity
  linarith only [hp, hn, hpos]

theorem flipThreeFactor {a d : ℝ} (hlo : 4052/10000 ≤ a) (hhi : a ≤ 4054/10000)
    (hd : 0 ≤ d) (hu : d ≤ 1/3) :
    PositiveFactor (minorThree a d 1 (flipRate a d)) d 3 := by
  have hz : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4052/10000) hlo
  have hplus : 0 < 1 + a := by positivity
  have hminus : 0 < 1 - a := by linarith
  refine ⟨(flipThreePositive a d - flipThreeNegative a d) / (a^3*(1-a)^6*(1+a)^2), ?_, ?_⟩
  · exact div_pos (flipThreeNumerator hlo hhi hd hu) (by positivity)
  · unfold flipThreePositive flipThreeNegative minorThree minorOne flipRate metricH metricG
    dsimp only
    field_simp [ne_of_gt hz, ne_of_gt hplus, ne_of_gt hminus]
    ring

#print axioms flipThreeFactor

/-- The rational rectangle used for the sign checks contains the spectral constant. -/
theorem spectralConstant_mem :
    4052/10000 ≤ 4 / Real.pi ^ 2 ∧ 4 / Real.pi ^ 2 ≤ 4054/10000 := by
  have hpi : 0 < Real.pi ^ 2 := by positivity
  constructor
  · apply (le_div_iff₀ hpi).2
    nlinarith [sq_nonneg (Real.pi - 3.1416),
      mul_nonneg (sub_nonneg.mpr Real.pi_lt_d4.le)
        (show 0 ≤ Real.pi + 3.1416 by positivity)]
  · apply (div_le_iff₀ hpi).2
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_d4.le)
      (show 0 ≤ Real.pi + 3.1415 by positivity)]

private theorem PositiveFactor.pos {value d : ℝ} {order : ℕ}
    (h : PositiveFactor value d order) (hd : 0 < d) : 0 < value := by
  obtain ⟨c, hc, rfl⟩ := h
  positivity

/-- Positivity of the metric pivot and both triples of minors at the spectral constant. -/
theorem spectral_minors_pos {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/3) :
    let a := 4 / Real.pi ^ 2
    0 < metricPivot a d ∧
    0 < minorOne a d (straightRate a d) ∧
    0 < minorTwo a d (-1) (straightRate a d) ∧
    0 < minorThree a d (-1) (straightRate a d) ∧
    0 < minorOne a d (flipRate a d) ∧
    0 < minorTwo a d 1 (flipRate a d) ∧
    0 < minorThree a d 1 (flipRate a d) := by
  obtain ⟨lo', hi'⟩ := spectralConstant_mem
  exact ⟨(metricFactor lo' hi' hd.le hu).pos hd,
    (straightOneFactor lo' hi' hd.le hu).pos hd,
    (straightTwoFactor lo' hi' hd.le hu).pos hd,
    (straightThreeFactor lo' hi' hd.le hu).pos hd,
    (flipOneFactor lo' hi' hd.le hu).pos hd,
    (flipTwoFactor lo' hi' hd.le hu).pos hd,
    (flipThreeFactor lo' hi' hd.le hu).pos hd⟩

#print axioms spectral_minors_pos

/-- The other scalar inequality on the orthogonal complement, for both transitions. -/
theorem complement_rates {a d : ℝ} (hlo : 4052/10000 ≤ a) (hhi : a ≤ 4054/10000)
    (hd : 0 ≤ d) (hu : d ≤ 1/3) :
    metricH a d * a ≤ straightRate a d ∧ metricH a d * a ≤ flipRate a d := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4052/10000) hlo
  have hplus : 0 < 1+a := by positivity
  have hminus : 0 < 1-a := by linarith
  let z := (2/(1+a))*d
  have znonneg : 0 ≤ z := by dsimp [z]; positivity
  have zle : z ≤ 1 := by
    dsimp [z]
    rw [div_mul_eq_mul_div, div_le_iff₀ hplus]
    linarith
  unfold metricH straightRate flipRate
  rw [div_mul_cancel₀ _ ha.ne']
  change 1-z ≤ 1-z+z^2/2-z^3/6 ∧ 1-z ≤ 1+(2/(1-a))*d+((2/(1-a))*d)^2/2
  constructor
  · nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr zle)]
  · have : 0 ≤ (2/(1-a))*d := by positivity
    nlinarith [sq_nonneg ((2/(1-a))*d)]

#print axioms complement_rates

/-- Completing squares using the trailing principal minors of a real symmetric ternary form. -/
private theorem ternary_nonneg (x y v b c e : ℝ) (hv : 0 < v) (hy : 0 < y*v - e^2)
    (hd : 0 < x*y*v + 2*b*c*e - x*e^2 - y*c^2 - v*b^2) (s t r : ℝ) :
    0 ≤ x*s^2 + y*t^2 + v*r^2 + 2*b*s*t + 2*c*s*r + 2*e*t*r := by
  let m := y*v - e^2
  let det := x*y*v + 2*b*c*e - x*e^2 - y*c^2 - v*b^2
  have hm : 0 < m := hy
  have hdet : 0 < det := hd
  apply nonneg_of_mul_nonneg_right _ (mul_pos hv hm)
  calc
    0 ≤ m*(v*r+c*s+e*t)^2 + ((v*b-c*e)*s+m*t)^2 + v*det*s^2 := by positivity
    _ = _ := by dsimp [m, det]; ring

def energy (g h u x y z : ℝ) := x^2 + y^2 + h*z^2 - 2*g*u*x*z

private theorem transfer_of_minors {a d l t u w : ℝ} (ht : t = -1 ∨ t = 1)
    (hu : u^2 = d) (hw : w^2 = a-d) (h₁ : 0 < minorOne a d l)
    (h₂ : 0 < minorTwo a d t l) (h₃ : 0 < minorThree a d t l) (s k r : ℝ) :
    energy (metricG a d) (metricH a d) u (s+t*u*r) (t*w*r) (u*s+w*k)
      ≤ l * energy (metricG a d) (metricH a d) u s k r := by
  unfold minorThree at h₃
  unfold minorTwo at h₂
  unfold minorOne at h₁ h₂ h₃
  dsimp only at h₂ h₃
  unfold energy
  generalize metricG a d = g at *
  generalize metricH a d = h at *
  obtain rfl : a = d+w^2 := by linarith
  subst d
  let X := l - 1 + (2*g-h)*u^2
  let Y := l - h*w^2
  let V := l*h - (u^2+w^2)
  let B := (g-h)*u*w
  let C := (-l*g-t+t*g*u^2)*u
  let E := t*g*u^2*w
  have hm : 0 < Y*V-E^2 := by
    dsimp [Y,V,E]
    linarith only [h₂]
  have hdet : 0 < X*Y*V+2*B*C*E-X*E^2-Y*C^2-V*B^2 := by
    dsimp [X,Y,V,B,C,E]
    linarith only [h₃]
  have hq := ternary_nonneg X Y V B C E h₁ hm hdet s k r
  dsimp [X,Y,V,B,C,E] at hq
  rcases ht with rfl | rfl <;> linarith only [hq]

/-- Both finite-dimensional transfer estimates at the tournament spectral constant. -/
theorem spectral_transfer_le {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/3) (s k r : ℝ) :
    let a := 4 / Real.pi^2
    let u := Real.sqrt d
    let w := Real.sqrt (a-d)
    let Q := energy (metricG a d) (metricH a d) u
    Q (s-u*r) (-w*r) (u*s+w*k) ≤ straightRate a d * Q s k r ∧
    Q (s+u*r) (w*r) (u*s+w*k) ≤ flipRate a d * Q s k r := by
  let a := 4 / Real.pi^2
  have had : 0 ≤ a-d := by
    have hlo := spectralConstant_mem.1
    change 4052/10000 ≤ a at hlo
    linarith
  obtain ⟨_, hm₁, hm₂, hm₃, hp₁, hp₂, hp₃⟩ := spectral_minors_pos hd hu
  have hU := Real.sq_sqrt hd.le
  have hW := Real.sq_sqrt had
  constructor
  · simpa only [neg_one_mul, ← sub_eq_add_neg, neg_mul, one_mul] using
      transfer_of_minors (Or.inl rfl) hU hW hm₁ hm₂ hm₃ s k r
  · simpa only [one_mul] using
      transfer_of_minors (Or.inr rfl) hU hW hp₁ hp₂ hp₃ s k r

#print axioms spectral_transfer_le

end
end TournamentFlipMetric
