import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeScheduleCost
import AFTD.Kb.Tcs.MultislopeOfflineCost

/-!
# multislope_horizon_obstruction

Topic: online_algorithms   Node: 35bb48f50998

Provenance: original. Related work: Tylor Meng, arXiv:2612.13287, §7, Randomized algorithms. https://arxiv.org/pdf/2612.13287#page=25 This is a finite certificate formulation of the rate question. The exponent and certificates are proposed here.

For natural n, real sequences b,l and a real R, there exist a natural k and real weights w and horizons T on Fin k, with all weights nonnegative, all horizons strictly positive and the weights summing to 1. For every real sequence t on the naturals the weighted sum of multislope_schedule_cost n b l t (T a) over a in Fin k is strictly greater than R times the weighted sum of multislope_offline_cost n b l (T a) using the same w. No other hypotheses.
-/

def multislope_horizon_obstruction (n : ℕ) (b l : ℕ → ℝ) (R : ℝ) : Prop := ∃ (k : ℕ) (w T : Fin k → ℝ),
    (∀ a, 0 ≤ w a ∧ 0 < T a) ∧ (∑ a, w a) = 1 ∧
    ∀ t : ℕ → ℝ, R * (∑ a, w a * multislope_offline_cost n b l (T a)) <
      ∑ a, w a * multislope_schedule_cost n b l t (T a)
