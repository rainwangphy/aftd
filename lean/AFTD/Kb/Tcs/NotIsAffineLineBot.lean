import AFTD.Prelude
import AFTD.Kb.Tcs.IsAffineLine

/-!
# not_is_affine_line_bot

Topic: combinatorics   Node: 4d7081a5ab13

Provenance: helper lemma. folklore

The empty affine subspace of the Euclidean plane ℝ² is not an affine line.
-/

/-- The empty affine subspace in ℝ² is not an affine line. -/
theorem not_is_affine_line_bot :
    ¬ is_affine_line (⊥ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := by
  intro h
  unfold is_affine_line at h
  rw [AffineSubspace.direction_bot] at h
  simp at h
