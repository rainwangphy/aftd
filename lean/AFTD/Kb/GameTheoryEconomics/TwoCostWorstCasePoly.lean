import AFTD.Prelude

/-!
# two_cost_worst_case_poly

Topic: mechanism_design   Node: d65880472e7e

Provenance: formalization of a published result. Source: arXiv:2612.03036, Theorem 5

The real-valued function two_cost_worst_case_poly : ℝ → ℝ defined by x ↦ 7 * x ^ 3 - 18 * x ^ 2 + 23 * x - 11.
-/

/-- The cubic polynomial function x ↦ 7x³ - 18x² + 23x - 11 whose unique real root is the two-cost welfare guarantee. -/
noncomputable def two_cost_worst_case_poly (x : ℝ) : ℝ := 7 * x ^ 3 - 18 * x ^ 2 + 23 * x - 11
