import AFTD.Prelude
import AFTD.Kb.Tcs.DiscountedRecoveryBound

/-!
# discounted_recovery_bound_pos

Topic: automata   Node: 705d8dad04b7

Provenance: helper lemma. arXiv:2612.01332 Section 3

For any real numbers m and lambda such that 0 < m and 1 < lambda, the recovery bound discounted_recovery_bound m lambda is strictly positive.
-/

/-- For positive m and lambda > 1, the recovery bound is strictly positive. -/
theorem discounted_recovery_bound_pos (m lambda : ℝ) (hm : 0 < m) (hlambda : 1 < lambda) : 0 < discounted_recovery_bound m lambda := by
  unfold discounted_recovery_bound
  positivity
