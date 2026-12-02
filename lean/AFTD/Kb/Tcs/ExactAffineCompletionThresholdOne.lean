import AFTD.Prelude
import AFTD.Kb.Tcs.ExactAffineCompletionThreshold

/-!
# exact_affine_completion_threshold_one

Topic: combinatorics   Node: c5947c3ad000

Provenance: formalization of a published result. Source: arXiv:2611.38615, Section 7

The exact affine completion threshold at defect t = 1 is Q(1) = 6.
-/

/-- At defect t = 1, the exact affine completion threshold is Q(1) = 6. -/
theorem exact_affine_completion_threshold_one : exact_affine_completion_threshold 1 = 6 := by first | (simp_all; done) | omega | decide | linarith | positivity | (aesop; done)
