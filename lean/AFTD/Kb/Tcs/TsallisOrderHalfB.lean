import AFTD.Prelude

/-!
# tsallis_order_half_b

Topic: information   Node: f469d8a07747

Provenance: formalization of a published result. Source: arXiv:2612.11578, Section 3.2, Eq. (28)

The binary order-1/2 Tsallis entropy b(p) = 2 * (Real.sqrt p + Real.sqrt (1 - p) - 1) for a real parameter p.
-/

/-- The binary order-1/2 Tsallis entropy b(p) = 2 * (sqrt(p) + sqrt(1 - p) - 1). -/
noncomputable def tsallis_order_half_b (p : ℝ) : ℝ := 2 * (Real.sqrt p + Real.sqrt (1 - p) - 1)
