import AFTD.Prelude

/-!
# SubspaceConfiguration

Topic: information   Node: 05eab9e36d56

Provenance: formalization of a published result. Source: arXiv:2612.07556, Section 5, p. 7

A subspace configuration over a field F and vector space V consists of two invertible linear operators T, M : V ≃ₗ[F] V and two subspaces S, P ≤ V.
-/

/-- A configuration of linear operators T, M and subspaces S, P on a vector space V. -/
structure SubspaceConfiguration (F V : Type*) [Field F] [AddCommGroup V] [Module F V] where
  T : V ≃ₗ[F] V
  M : V ≃ₗ[F] V
  S : Submodule F V
  P : Submodule F V
