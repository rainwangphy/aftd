import AFTD.Prelude

/-!
# cv_parallel

Topic: quantum_mechanics   Node: 7957f215a3c0

Provenance: formalization of a published result. Source: arXiv:2612.01750

The continuous-variable parallel composition rule for squared ratio-negativity values a and b, defined as max(a, b) / (max(a, b) + (1 - a) * (1 - b)).
-/

/-- Continuous-variable parallel concentration rule for squared ratio-negativity. -/
noncomputable def cv_parallel (a b : ℝ) : ℝ :=
  max a b / (max a b + (1 - a) * (1 - b))
