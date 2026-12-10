import AFTD.Prelude

/-!
# symmetric_power_stability_j

Topic: information   Node: 02f80ba5bc4b

Provenance: formalization of a published result. Source: arXiv:2612.13118:284

For a power parameter p and value u, the symmetric power stability function J_p(u) is defined as ((1 + u) / 2)^p + ((1 - u) / 2)^p.
-/

/-- The symmetric power stability profile function J_p(u) = ((1 + u) / 2)^p + ((1 - u) / 2)^p. -/
noncomputable def symmetric_power_stability_j (p u : ℝ) : ℝ := ((1 + u) / 2) ^ p + ((1 - u) / 2) ^ p
