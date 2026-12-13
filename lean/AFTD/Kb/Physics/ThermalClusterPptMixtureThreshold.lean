import AFTD.Prelude
import AFTD.Kb.Physics.IsPptMixtureState
import AFTD.Kb.Physics.ThermalClusterPathState

/-!
# thermal_cluster_ppt_mixture_threshold

Topic: statistical_mechanics   Node: 8bff04be19a1

Provenance: formalization of a published result. Source: OP-3533

For n : ℕ, thermal_cluster_ppt_mixture_threshold n is the real infimum sInf {p : ℝ | 0 ≤ p ∧ p ≤ 1/2 ∧ is_ppt_mixture_state n (thermal_cluster_path_state n p)}.
-/

/-- The infimum noise parameter p in [0, 1/2] for which the thermal cluster state on n qubits is a PPT mixture. -/
noncomputable def thermal_cluster_ppt_mixture_threshold (n : ℕ) : ℝ := sInf {p : ℝ | 0 ≤ p ∧ p ≤ 1/2 ∧ is_ppt_mixture_state n (thermal_cluster_path_state n p)}
