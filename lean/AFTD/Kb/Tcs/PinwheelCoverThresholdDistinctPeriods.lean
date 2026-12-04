import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCoverThreshold
import AFTD.Kb.Tcs.PinwheelCoverThresholdLowerBound
import AFTD.Kb.Tcs.PinwheelCoverThresholdUpperBound

/-!
# pinwheel_cover_threshold_distinct_periods

Topic: algorithms   Node: 0175ca1108f0

Provenance: formalization of a published result. Source: Aarav Jalan, A Sharp Density Threshold for Pinwheel Covering with Three Distinct Periods, §§1–2 and Conjecture 8.1, https://arxiv.org/html/2612.00099v1.

For every natural k with k≥2, the real number pinwheel_cover_threshold k (the infimum of density guarantees for covering schedules with at most k distinct positive integer periods) equals the finite sum over the natural indices j=0,…,k−2 of the real number 1/(2^j+1), plus the real number 1/2^(k−1).
-/

theorem pinwheel_cover_threshold_distinct_periods (k : ℕ) (hk : 2 ≤ k) :
    pinwheel_cover_threshold k =
      (∑ j ∈ Finset.range (k - 1), 1 / ((2 : ℝ) ^ j + 1)) + 1 / (2 : ℝ) ^ (k - 1) := by exact le_antisymm (pinwheel_cover_threshold_upper_bound k hk) (pinwheel_cover_threshold_lower_bound k hk)
