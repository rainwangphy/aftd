import AFTD.Prelude

/-!
# qubit_von_neumann_entropy

Topic: quantum_mechanics   Node: 83b82d5f742a

Provenance: formalization of a published result. Source: arXiv:2612.06097

The von Neumann entropy of a 2 by 2 positive semidefinite complex matrix M, defined as the sum of -lambda * ln lambda over its two eigenvalues.
-/

/-- Von Neumann entropy of a 2x2 positive semidefinite matrix. -/
noncomputable def qubit_von_neumann_entropy (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  let tr := (Matrix.trace M).re
  let d := (Matrix.det M).re
  let disc := Real.sqrt (max 0 (tr ^ 2 - 4 * d))
  let ev1 := (tr + disc) / 2
  let ev2 := (tr - disc) / 2
  Real.negMulLog ev1 + Real.negMulLog ev2
