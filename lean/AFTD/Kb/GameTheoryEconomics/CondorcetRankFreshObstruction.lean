import AFTD.Prelude

/-!
# condorcet_rank_fresh_obstruction

Topic: social_choice   Node: 13bdc98012b8

Provenance: original. Related work: OP-4157, IN-2651. Original obstruction to a proposed rank extension. This is part of the independent attempt on condorcet_dimension_le_four motivated by the opposition bounds in https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/redraw_tests.md.

There is an integer-weighted distribution of positive total mass on seven chronological ternary digits. Each digit has marginal proportions .604, .149, .247. At every prefix each next-digit mass is at least .085 times its marginal proportion times the prefix mass. For every subset the masses of all digits in the subset being zero or being below two have proportions at least .604 and .753 respectively raised to the subset size. Let F be that digits 0,1,5 are zero, G that 2,3,4,6 are below two, and H that all seven are zero. The sum of the proportions of F, G and H is strictly less than .3567 plus the proportion of F intersect G.
-/

namespace RankFresh
abbrev Law := ℕ → ℕ

-- Read the seven chronological digits in base three, most significant first.
-- The low bits of a and b ask respectively for digits zero and digits below two.
def count (D : Law) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, h, _, _ => D h
  | k+1, h, a, b =>
    count D k (3*h) (a/2) (b/2) +
    if a%2=1 then 0 else count D k (3*h+1) (a/2) (b/2) +
      if b%2=1 then 0 else count D k (3*h+2) (a/2) (b/2)
def mass (D : Law) (a b : ℕ) := count D 7 0 a b
def bits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, t => t%2 + bits k (t/2)

def fresh (D : Law) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, h =>
    let t := count D (k+1) h 0 0
    decide (17*604*t ≤ 200000*count D k (3*h) 0 0) &&
    decide (17*149*t ≤ 200000*count D k (3*h+1) 0 0) &&
    decide (17*247*t ≤ 200000*count D k (3*h+2) 0 0) &&
    fresh D k (3*h) && fresh D k (3*h+1) && fresh D k (3*h+2)
def productTest (D : Law) (s : ℕ) :=
  mass D 0 0 * 604^(bits 7 s) ≤ 1000^(bits 7 s) * mass D s 0 ∧
  mass D 0 0 * 753^(bits 7 s) ≤ 1000^(bits 7 s) * mass D 0 s
def flat (D : Law) : Prop :=
  ∀ i : Fin 7, 1000*mass D (2^i.val) 0 = 604*mass D 0 0 ∧
    1000*mass D 0 (2^i.val) = 753*mass D 0 0
-- Mask 35 is ranks 0,1,5 and mask 92 ranks 2,3,4,6.
def loses (D : Law) : Prop :=
  10000 * (mass D 35 0 + mass D 0 92 + mass D 127 0) <
    3567 * mass D 0 0 + 10000 * mass D 35 92

def cell : ℕ → ℕ → ℕ
  | 0, j => [29361780892, 67318773648, 2085797199, 52567545519, 1513238229, 64702388974].getD j 0
  | 1, j => [28427990592, 374850059, 621395736, 53251101, 13136447, 964771221].getD j 0
  | 2, j => [1482069181, 19542490, 32395940, 2776201, 684858, 50297529].getD j 0
  | 3, j => [26610764231, 350888204, 581673734, 49847086, 12296715, 903099338].getD j 0
  | 4, j => [266954508, 3520049, 5835249, 4902374869, 64642469, 107158993].getD j 0
  | 5, j => [34491519, 454803, 753936, 633405132, 8352048, 13845342].getD j 0
  | 6, j => [32395940, 427171, 708130, 594921742, 7844608, 13004149].getD j 0
  | 7, j => [6503431, 85754, 142156, 119429543, 1574792, 2610561].getD j 0
  | 8, j => [1443038, 19028, 31543, 26500063, 349428, 579254].getD j 0
  | 9, j => [171438, 2261, 3747, 3148302, 41513, 68821].getD j 0
  | 10, j => [51026010277, 959998728, 23370066829, 136377168, 33642712, 2470798981].getD j 0
  | 11, j => [88924170, 21936592, 1611074291, 3116306, 768758, 56459354].getD j 0
  | 12, j => [1172550, 289255, 21243545, 21532800, 5311899, 390118232].getD j 0
  | 13, j => [5411510, 1334959, 98042466, 189644, 46783, 3435853].getD j 0
  | 14, j => [56120320420, 739999733, 1226710967, 1966710700, 25932949, 42989519].getD j 0
  | 15, j => [18836282718, 248374280, 411734545, 660700993, 11862980878, 270187327].getD j 0
  | 16, j => [21243545, 5240543, 384877688, 390118232, 96237776, 7067926008].getD j 0
  | 17, j => [119773035, 29546659, 2169975355, 12796074745, 542597318, 29253055869].getD j 0
  | 18, j => [2316160, 571371, 41962793, 42534164, 10492699, 770608243].getD j 0
  | 19, j => [174873398, 43139298, 3168250374, 603257255, 148816781, 10929449809].getD j 0

  | _, _ => 0
def idx : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 5 => 4
  | 6 => 5 | 7 => 6 | 10 => 7 | 11 => 8 | _ => 9
def freq : ℕ → ℕ
  | 0 => 604 | 1 => 149 | _ => 247
def tag : ℕ → ℕ
  | 0 => 0 | 1 => 1 | _ => 5

def table (v : ℕ) : ℕ :=
  let i := v/729%3
  let j := v/243%3
  let k := v/3%3
  let a := idx (tag (v/81%3)+tag (v/27%3)+tag (v/9%3))
  cell (if i+j=0 then a else 10+a) (if k=0 then v%3 else 3+v%3) *
  freq i * freq j * (if i+j=0 then 635184 else 364816) *
  (if k=0 then 396 else freq k)

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

lemma positive : 0 < mass table 0 0 := by decide +kernel
lemma chronological : fresh table 7 0 = true := by decide +kernel
lemma margins : flat table := by unfold flat; decide +kernel
lemma obstruction : loses table := by unfold loses; decide +kernel
lemma powers : ∀ s : Fin 128, productTest table s.val := by
  unfold productTest
  decide +kernel
end RankFresh

theorem condorcet_rank_fresh_obstruction :
    ∃ D : RankFresh.Law, 0 < RankFresh.mass D 0 0 ∧ RankFresh.fresh D 7 0 = true ∧ RankFresh.flat D ∧
      (∀ s : Fin 128, RankFresh.productTest D s.val) ∧ RankFresh.loses D := by
  exact ⟨RankFresh.table,RankFresh.positive,RankFresh.chronological,RankFresh.margins,RankFresh.powers,RankFresh.obstruction⟩
