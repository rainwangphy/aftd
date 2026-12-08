import AFTD.Prelude
import AFTD.Kb.Tcs.SubspaceConfigurationViolation
import AFTD.Kb.Tcs.SubspaceConfiguration

/-!
# subspace_configuration_parity_le_dim_add_violation

Topic: information   Node: 338b010a8558

Provenance: formalization of a published result. Source: arXiv:2612.07556, Lemma 3(a)

For every subspace configuration on a finite-dimensional vector space V of dimension D with parity subspace P of dimension P_dim and total violation V_viol, 2 * P_dim ≤ D + V_viol.
-/

/-- Part (a) of the parity bound: 2P ≤ D + V. -/
theorem subspace_configuration_parity_le_dim_add_violation {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] (C : SubspaceConfiguration F V) : 2 * Module.finrank F C.P ≤ Module.finrank F V + subspace_configuration_violation C := by
  have h1 : Module.finrank F ↥(Submodule.map (C.T : V →ₗ[F] V) C.P) = Module.finrank F C.P :=
    LinearEquiv.finrank_map_eq C.T C.P
  have h2 : Module.finrank F ↥(C.P ⊔ Submodule.map (C.T : V →ₗ[F] V) C.P) +
      Module.finrank F ↥(C.P ⊓ Submodule.map (C.T : V →ₗ[F] V) C.P) =
      Module.finrank F ↥C.P + Module.finrank F ↥(Submodule.map (C.T : V →ₗ[F] V) C.P) :=
    Submodule.finrank_sup_add_finrank_inf_eq C.P _
  have h3 : Module.finrank F ↥(C.P ⊔ Submodule.map (C.T : V →ₗ[F] V) C.P) ≤ Module.finrank F V :=
    Submodule.finrank_le _
  have h4 : Module.finrank F ↥(C.P ⊓ Submodule.map (C.T : V →ₗ[F] V) C.P) ≤
      subspace_configuration_violation C := by
    simp only [subspace_configuration_violation]
    omega
  have key : 2 * Module.finrank F C.P =
      Module.finrank F ↥(C.P ⊔ Submodule.map (C.T : V →ₗ[F] V) C.P) +
        Module.finrank F ↥(C.P ⊓ Submodule.map (C.T : V →ₗ[F] V) C.P) := by
    rw [h2, h1]; ring
  calc 2 * Module.finrank F C.P =
        Module.finrank F ↥(C.P ⊔ Submodule.map (C.T : V →ₗ[F] V) C.P) +
          Module.finrank F ↥(C.P ⊓ Submodule.map (C.T : V →ₗ[F] V) C.P) := key
    _ ≤ Module.finrank F V + subspace_configuration_violation C := Nat.add_le_add h3 h4
