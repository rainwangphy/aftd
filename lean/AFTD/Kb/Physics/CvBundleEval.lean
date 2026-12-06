import AFTD.Prelude

/-!
# cv_bundle_eval

Topic: quantum_mechanics   Node: 1b28d9b618b6

Provenance: original. Related work: folklore

The continuous-variable parallel bundle evaluation function B_j(t) = t / (t + (1 - t)^j).
-/

/-- The continuous-variable parallel bundle evaluation function B_j(t) = t / (t + (1 - t)^j). -/
noncomputable def cv_bundle_eval (j : ℕ) (t : ℝ) : ℝ := t / (t + (1 - t) ^ j)
