import AFTD.Prelude
import AFTD.Kb.Tcs.RandHeavyTestProb

/-!
# rand_heavy_test_prob_le_one

Topic: online_algorithms   Node: c46fffa0987e

Provenance: formalization of a published result. Source: arXiv:2612.41539, A tighter analysis of randomized cycle exploration, Definition 1

For any α > 0 and a > 0, the direct transition probability of RandHeavyTest_α is at most 1.
-/

/-- The transition probability of RandHeavyTest_α is at most 1. -/
theorem rand_heavy_test_prob_le_one (α a b d : ℝ) (hα : 0 < α) (ha : 0 < a) :
    rand_heavy_test_prob α a b d ≤ 1 := by
  unfold rand_heavy_test_prob
  split_ifs with h
  · exact le_rfl
  · have hprod : 0 < α * a := mul_pos hα ha
    have hpos : 0 < b - d - a := by linarith
    rw [div_le_one hpos]
    linarith
