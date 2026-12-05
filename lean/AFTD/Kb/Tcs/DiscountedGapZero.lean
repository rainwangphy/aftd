import AFTD.Prelude
import AFTD.Kb.Tcs.DiscountedGap
import AFTD.Kb.Tcs.DiscountedValue

/-!
# discounted_gap_zero

Topic: automata   Node: 5d1b0e71781d

Provenance: helper lemma. arXiv:2612.01332 Section 2

The gap of an empty run of length 0 is zero: discounted_gap lambda w 0 = 0.
-/

/-- The gap of a run of length 0 is 0. -/
theorem discounted_gap_zero (lambda : ℝ) (w : ℕ → ℝ) : discounted_gap lambda w 0 = 0 := by
  simp [discounted_gap, discounted_value]
