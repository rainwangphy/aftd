import AFTD.Prelude
import AFTD.Kb.Tcs.IsCircleRegularRotation

/-!
# regular_points_is_circle_regular_rotation

Topic: graphs   Node: cc0d2e1ed722

Provenance: helper lemma. OP-3097

For any natural number k, the canonical configuration mapping each index i : Fin k to i/k is a circle rotation of the regular arrangement.
-/

/-- The canonical evenly spaced points a_i = i/k form a circle rotation of the regular arrangement. -/
theorem regular_points_is_circle_regular_rotation (k : ℕ) : is_circle_regular_rotation k (fun i : Fin k => (i : ℝ) / (k : ℝ)) := by
  use 0, Equiv.refl (Fin k)
  intro i
  use 0
  simp
