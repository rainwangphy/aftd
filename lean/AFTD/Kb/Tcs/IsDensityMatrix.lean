import AFTD.Prelude

/-!
# is_density_matrix

Topic: quantum   Node: bbcdbe1d4331

Provenance: formalization of a published result. Source: arXiv:2612.05055 Section 1

A density matrix on a finite-dimensional Hilbert space is a positive semidefinite complex matrix with trace equal to 1.
-/

/-- A density matrix is a positive semidefinite complex matrix with trace equal to 1. -/
def is_density_matrix {d : Type*} [Fintype d] (ρ : Matrix d d ℂ) : Prop := open scoped ComplexOrder in ρ.PosSemidef ∧ ρ.trace = 1
