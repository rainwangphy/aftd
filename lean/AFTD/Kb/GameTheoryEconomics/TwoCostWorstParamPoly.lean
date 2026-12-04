import AFTD.Prelude

/-!
# two_cost_worst_param_poly

Topic: mechanism_design   Node: 84bf400c9136

Provenance: formalization of a published result. Source: arXiv:2612.03036, Theorem 5

The real-valued function two_cost_worst_param_poly : ℝ → ℝ defined by q ↦ q ^ 3 - q ^ 2 + 2 * q - 1.
-/

/-- The cubic polynomial function q ↦ q³ - q² + 2q - 1 whose unique root in (0, 1) minimizes R(q). -/
noncomputable def two_cost_worst_param_poly (q : ℝ) : ℝ := q ^ 3 - q ^ 2 + 2 * q - 1
