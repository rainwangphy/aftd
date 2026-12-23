import AFTD.Prelude

/-!
# condorcet_rank_crossing_ceiling

Topic: social_choice   Node: 32628d1fff6e

Provenance: helper lemma. OP-4157, IN-2651. Step in testing the common-cutoff invariant for condorcet_dimension_le_four. The question concerns repeated uniform replies to four candidates, motivated by the four-seat opposition model in https://hexagonmath.org/pdf/2611.00898v1 and the independent-sampling upper bound in https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/two_replies.md.

With four independent inputs having probabilities 1/2,1/4,1/4 on three levels, let p(i,j) and q(i,j) be probabilities of reply levels at least one and at least two given i middle and j top inputs. Assume 0≤q≤p≤1, marginal probabilities 1/2 and 1/4, and that replacing a low input by either higher level cannot reduce p, while replacing a middle by a top cannot reduce q. The probability of meeting or beating the maximum is at most 633/1280.
-/

namespace RankCross
abbrev Table := ℕ → ℕ → ℝ

def mid (p : Table) : ℝ := 32*p 1 0 + 24*p 2 0 + 8*p 3 0 + p 4 0

def high (p : Table) : ℝ :=
  32*p 0 1 + 48*p 1 1 + 24*p 0 2 + 24*p 2 1 + 24*p 1 2 +
  8*p 0 3 + 4*p 3 1 + 6*p 2 2 + 4*p 1 3 + p 0 4

def total (p : Table) : ℝ := 16*p 0 0 + mid p + high p

set_option maxHeartbeats 1600000

lemma price (p q : Table)
    (bound : ∀ i j : ℕ, i+j ≤ 4 → 0 ≤ q i j ∧ q i j ≤ p i j ∧ p i j ≤ 1)
    (low : ∀ i j : ℕ, i+j < 4 → p i j ≤ p (i+1) j ∧ p i j ≤ p i (j+1))
    (top : ∀ i j : ℕ, i+j < 4 → q (i+1) j ≤ q i (j+1)) :
    23*mid p - 12*high p + 4*high q ≤ 351 := by
  have h (i j : ℕ) (a : i+j ≤ 4) : q i j ≤ p i j := (bound i j a).2.1
  have u (i j : ℕ) (a : i+j ≤ 4) : p i j ≤ 1 := (bound i j a).2.2
  unfold mid high
  linarith only [h 0 1 (by decide), (bound 0 1 (by decide)).1,
    h 1 1 (by decide), h 0 2 (by decide), h 2 1 (by decide), h 1 2 (by decide),
    h 0 3 (by decide), h 3 1 (by decide), h 2 2 (by decide), h 1 3 (by decide), h 0 4 (by decide),
    u 2 0 (by decide), u 3 0 (by decide), u 4 0 (by decide),
    (low 1 0 (by decide)).2, (low 2 0 (by decide)).2, (low 1 1 (by decide)).2,
    (low 3 0 (by decide)).1, (low 2 1 (by decide)).1, (low 2 1 (by decide)).2,
    top 0 1 (by decide), top 1 1 (by decide), top 0 2 (by decide),
    top 2 1 (by decide), top 1 2 (by decide), top 0 3 (by decide)]
end RankCross

open RankCross

theorem condorcet_rank_crossing_ceiling (p q : RankCross.Table)
    (bound : ∀ i j : ℕ, i+j ≤ 4 → 0 ≤ q i j ∧ q i j ≤ p i j ∧ p i j ≤ 1)
    (law : RankCross.total p = 128) (tail : RankCross.total q = 64)
    (low : ∀ i j : ℕ, i+j < 4 → p i j ≤ p (i+1) j ∧ p i j ≤ p i (j+1))
    (top : ∀ i j : ℕ, i+j < 4 → q (i+1) j ≤ q i (j+1)) :
    (16 + RankCross.mid p + RankCross.high q)/256 ≤ 633/1280 := by
  have a := price p q bound low top
  have b : 0 ≤ p 0 0 := (bound 0 0 (by decide)).1.trans (bound 0 0 (by decide)).2.1
  have c : 0 ≤ mid q := by
    unfold mid
    linarith only [(bound 1 0 (by decide)).1, (bound 2 0 (by decide)).1,
      (bound 3 0 (by decide)).1, (bound 4 0 (by decide)).1]
  unfold total at law tail
  linarith only [law,tail,a,b,c,(bound 0 0 (by decide)).1]
