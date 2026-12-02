import AFTD.Prelude
import AFTD.Kb.Tcs.ExactAffineCompletionThreshold

/-!
# exact_affine_completion_threshold_zero

Topic: combinatorics   Node: e0622a50133b

Provenance: formalization of a published result. Source: arXiv:2611.38615, Section 7

The exact affine completion threshold at defect t = 0 is Q(0) = 1.
-/

/-- At defect t = 0, the exact affine completion threshold is Q(0) = 1. -/
theorem exact_affine_completion_threshold_zero : exact_affine_completion_threshold 0 = 1 := by first | (simp_all; done) | omega | decide | linarith | positivity | (aesop; done)
