import AFTD.Prelude
import AFTD.Kb.Tcs.StrictlyInterlaces

/-!
# strictly_interlaces_x_x_sq_sub_one

Topic: combinatorics   Node: e04d45e7cdb8

Provenance: helper lemma. folklore

The polynomial X strictly interlaces X^2 - 1.
-/

/-- The polynomial X strictly interlaces X^2 - 1. -/
theorem strictly_interlaces_x_x_sq_sub_one :
    strictly_interlaces Polynomial.X (Polynomial.X ^ 2 - 1) := by
  unfold strictly_interlaces
  refine ⟨by simp, by simp, by simp, ?_, by simp, ?_, by simp⟩
  · rw [show (Polynomial.X ^ 2 - 1 : Polynomial ℝ).natDegree = 2 by compute_degree!]
    rw [show (Polynomial.X ^ 2 - 1 : Polynomial ℝ) =
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X + Polynomial.C 1) by
      norm_num
      ring]
    rw [Polynomial.roots_mul]
    · rw [Polynomial.roots_X_sub_C, Polynomial.roots_X_add_C]
      norm_num
    · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_add_C_ne_zero 1)
  · right
    compute_degree!
