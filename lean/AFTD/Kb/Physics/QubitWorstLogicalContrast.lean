import AFTD.Prelude
import AFTD.Kb.Physics.QubitSubspaceLogicalContrast

/-!
# qubit_worst_logical_contrast

Topic: quantum_mechanics   Node: 29a9739eb711

Provenance: formalization of a published result. Source: knowledgebase, OP-3725

For a family A of n−1 complex n×n matrices on ℂⁿ, the worst-case logical contrast W(A) is the infimum over all complex submodules E of ℂⁿ of dimension 2 of qubit_subspace_logical_contrast A E.
-/

/-- The minimax logical contrast W(A), defined as the infimum over 2-dimensional subspaces E of the worst-case logical contrast in E. -/
noncomputable def qubit_worst_logical_contrast {n : ℕ}
    (A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sInf { qubit_subspace_logical_contrast A E | (E : Submodule ℂ (Fin n → ℂ)) (_ : Module.finrank ℂ E = 2) }
