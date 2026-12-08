import AFTD.Prelude
import AFTD.Kb.Tcs.SubspaceConfiguration

/-!
# subspace_configuration_violation

Topic: information   Node: 36961b80d1d9

Provenance: formalization of a published result. Source: arXiv:2612.07556, Section 5, eq. (3)

The violation V of a subspace configuration is the sum of five nonnegative dimension terms: v_times = rank(M T - T^2 M), v_M = S - dim{x in S : M x in S}, v_S = S - dim(S cap P), v_P = P - dim{x in P : T^2 x in P}, and v_cap = dim(P cap T P).
-/

/-- The total violation V of a subspace configuration. -/
noncomputable def subspace_configuration_violation {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (C : SubspaceConfiguration F V) : ℕ := Module.finrank F (LinearMap.range ((C.M : V →ₗ[F] V) * (C.T : V →ₗ[F] V) - (C.T : V →ₗ[F] V) ^ 2 * (C.M : V →ₗ[F] V))) +
  (Module.finrank F C.S - Module.finrank F ↥(C.S ⊓ Submodule.comap (C.M : V →ₗ[F] V) C.S)) +
  (Module.finrank F C.S - Module.finrank F ↥(C.S ⊓ C.P)) +
  (Module.finrank F C.P - Module.finrank F ↥(C.P ⊓ Submodule.comap ((C.T : V →ₗ[F] V) ^ 2) C.P)) +
  Module.finrank F ↥(C.P ⊓ Submodule.map (C.T : V →ₗ[F] V) C.P)
