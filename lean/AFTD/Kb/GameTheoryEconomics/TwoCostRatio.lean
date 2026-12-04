import AFTD.Prelude

/-!
# two_cost_ratio

Topic: mechanism_design   Node: d29574093cd2

Provenance: formalization of a published result. Source: arXiv:2612.03036, Theorem 5

The welfare guarantee ratio R(q) = (1 + 2q³ + q⁴) / (1 + q² + 2q³) for parameter q.
-/

/-- The welfare guarantee ratio R(q) for two-cost sellers as a function of q = sqrt(1 - a). -/
noncomputable def two_cost_ratio (q : ℝ) : ℝ := (1 + 2 * q ^ 3 + q ^ 4) / (1 + q ^ 2 + 2 * q ^ 3)
