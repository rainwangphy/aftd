import AFTD.Prelude
import AFTD.Kb.Physics.ThermalClusterPathState
import AFTD.Kb.Physics.IsBiseparableState

/-!
# thermal_cluster_biseparable_threshold

Topic: statistical_mechanics   Node: fd70ce4f8d61

Provenance: formalization of a published result. Source: OP-3533

For n : ℕ, thermal_cluster_biseparable_threshold n is the real infimum sInf {p : ℝ | 0 ≤ p ∧ p ≤ 1/2 ∧ is_biseparable_state n (thermal_cluster_path_state n p)}.
-/

/-- The infimum noise parameter p in [0, 1/2] for which the thermal cluster state on n qubits is biseparable. -/
noncomputable def thermal_cluster_biseparable_threshold (n : ℕ) : ℝ := sInf {p : ℝ | 0 ≤ p ∧ p ≤ 1/2 ∧ is_biseparable_state n (thermal_cluster_path_state n p)}
