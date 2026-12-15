import AFTD.Prelude
import AFTD.Kb.Physics.DvRepeaterParallel

/-!
# dv_repeater_map

Topic: quantum_mechanics   Node: 6772c2aac075

Provenance: formalization of a published result. Source: arXiv:2612.01750, Example 4.29

For a boolean bit b, repeater width k, and concurrence c, the repeater map is F_0(c) = P_k(c^2) if b is false and F_1(c) = P_k(c)^2 if b is true.
-/

/-- The two dual hierarchical repeater maps: F_0 is series-then-parallel and F_1 is parallel-then-series. -/
noncomputable def dv_repeater_map (k : ℕ) (b : Bool) (c : ℝ) : ℝ :=
  if b then (dv_repeater_parallel k c) ^ 2 else dv_repeater_parallel k (c ^ 2)
