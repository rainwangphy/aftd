import AFTD.Prelude
import AFTD.Kb.Tcs.SubspaceConfigurationParityLeDimAddViolation
import AFTD.Kb.Tcs.SubspaceConfigurationParityEqZeroOfViolationZero
import AFTD.Kb.Tcs.SubspaceConfiguration
import AFTD.Kb.Tcs.SubspaceConfigurationViolation

/-!
# subspace_configuration_parity_dimension_bound

Topic: information   Node: ffe308c7dac3

Provenance: formalization of a published result. Source: arXiv:2612.07556, Lemma 3

For every subspace configuration on a finite-dimensional vector space V of dimension D with parity subspace P of dimension P_dim and violation V_viol: (a) 2 * P_dim ≤ D + V_viol; and (b) if V_viol = 0, then P_dim = 0.
-/

/-- Lemma 3 (Parity bound): for every configuration, 2P ≤ D + V, and if V = 0 then P = 0. -/
theorem subspace_configuration_parity_dimension_bound {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] (C : SubspaceConfiguration F V) : (2 * Module.finrank F C.P ≤ Module.finrank F V + subspace_configuration_violation C) ∧ (subspace_configuration_violation C = 0 → Module.finrank F C.P = 0) := by
  exact ⟨subspace_configuration_parity_le_dim_add_violation C,
    subspace_configuration_parity_eq_zero_of_violation_zero C⟩
