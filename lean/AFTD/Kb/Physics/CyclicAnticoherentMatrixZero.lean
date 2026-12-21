import AFTD.Prelude
import AFTD.Kb.Physics.CyclicAnticoherentMatrix

/-!
# cyclic_anticoherent_matrix_zero

Topic: quantum_mechanics   Node: 8ee551d95bec

Provenance: helper lemma. folklore

For all natural numbers t and N, evaluating cyclic_anticoherent_matrix on the constantly zero sequence yields the zero matrix.
-/

/-- The cyclic anticoherent matrix evaluated on the zero phase sequence is zero. -/
theorem cyclic_anticoherent_matrix_zero (t N : ℕ) :
    cyclic_anticoherent_matrix t N 0 = 0 := by
  ext a b
  simp [cyclic_anticoherent_matrix]
