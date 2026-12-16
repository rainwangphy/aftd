import AFTD.Prelude
import AFTD.Kb.Physics.PairLogicalContrast
import AFTD.Kb.Physics.IsOrthonormalPair

/-!
# qubit_subspace_logical_contrast

Topic: quantum_mechanics   Node: 55cf1dea1654

Provenance: formalization of a published result. Source: knowledgebase, OP-3725

For a family A of n−1 complex n×n matrices and a complex submodule E of ℂⁿ, the subspace logical contrast is the supremum of pair_logical_contrast A x y over all pairs of vectors x, y ∈ E satisfying is_orthonormal_pair x y.
-/

/-- The worst-case logical contrast in a subspace E, defined as the supremum of pair_logical_contrast A x y over orthonormal x, y ∈ E. -/
noncomputable def qubit_subspace_logical_contrast {n : ℕ}
    (A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ) (E : Submodule ℂ (Fin n → ℂ)) : ℝ :=
  sSup { pair_logical_contrast A x y | (x) (y) (_ : x ∈ E) (_ : y ∈ E) (_ : is_orthonormal_pair x y) }
