import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainStiffness

/-!
# three_mass_spring_chain_pencil_det

Topic: classical_mechanics   Node: ca46d39ff2c3

Provenance: helper lemma. serves three_mass_odd_gap_chain_contrast_lower_bound and three_mass_odd_gap_chain_of_odd_gaps (OP-3551): the characteristic determinant of a chain of three masses

For k : Fin 2 → ℝ, m : Fin 3 → ℝ and real x, det(spring_chain_stiffness k − x • diagonal m) = (k 0 − x m 0) ((k 0 + k 1 − x m 1)(k 1 − x m 2) − k 1 k 1) − k 0 k 0 (k 1 − x m 2).
-/

theorem three_mass_spring_chain_pencil_det (k : Fin 2 → ℝ) (m : Fin 3 → ℝ) (x : ℝ) :
    (spring_chain_stiffness k - x • Matrix.diagonal m).det =
      (k 0 - x * m 0) * ((k 0 + k 1 - x * m 1) * (k 1 - x * m 2) - k 1 * k 1) - k 0 * k 0 * (k 1 - x * m 2) := by
  rw [Matrix.det_fin_three]
  simp [spring_chain_stiffness, Fin.sum_univ_two, Matrix.diagonal]
  ring
