import AFTD.Prelude
import AFTD.Kb.Tcs.RandHeavyTestProb

/-!
# rand_heavy_test_prob_pos

Topic: online_algorithms   Node: e2754ec43bca

Provenance: formalization of a published result. Source: arXiv:2612.41539, A tighter analysis of randomized cycle exploration, Definition 1

For any α > 0 and a > 0, the direct transition probability of RandHeavyTest_α is strictly positive.
-/

/-- The transition probability of RandHeavyTest_α is strictly positive. -/
theorem rand_heavy_test_prob_pos (α a b d : ℝ) (hα : 0 < α) (ha : 0 < a) :
    0 < rand_heavy_test_prob α a b d := by
  unfold rand_heavy_test_prob
  split_ifs with h
  · exact zero_lt_one
  · have hprod : 0 < α * a := mul_pos hα ha
    have hpos : 0 < b - d - a := by linarith
    exact div_pos hprod hpos
