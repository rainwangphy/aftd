import AFTD.Prelude
import AFTD.Kb.Tcs.CycleGapRayleighMax

/-!
# cycle_gap_optimal_coeff

Topic: graphs   Node: a9777a0ac1d3

Provenance: formalization of a published result. Source: arXiv:2612.13631, OP-3534

Given k, r : ℕ, cycle_gap_optimal_coeff k r is the infimum of cycle_gap_rayleigh_max k g h over all g : Fin (2 * k) with Odd g.val and g.val ≤ k, and all h : Fin (2 * k) → ℤ with ∑ j, h j = (r : ℤ).
-/

/-- Optimal gap correction coefficient L_{k,r} for cycle shortcuts. -/
noncomputable def cycle_gap_optimal_coeff (k r : ℕ) : ℝ := sInf { cycle_gap_rayleigh_max k g h | (g : Fin (2 * k)) (_ : Odd g.val ∧ g.val ≤ k)
    (h : Fin (2 * k) → ℤ) (_ : ∑ j, h j = (r : ℤ)) }
