import AFTD.Prelude
import AFTD.Kb.Tcs.MatrixCoordinateCut

/-!
# matrix_coordinate_cut_ratio

Topic: quantum   Node: f078f28b50ed

Provenance: helper lemma. Definition for OP-4063, the comparison of qubit coherence with skew matrix cuts.

Divide the largest Euclidean operator norm of a coordinate cut of S by the Euclidean operator norm of S. The empty and full cuts contribute zero.
-/

/-- Divide the largest Euclidean operator norm of a coordinate cut of S by the Euclidean operator norm of S. The empty and full cuts contribute zero. -/
noncomputable def matrix_coordinate_cut_ratio {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  open scoped Matrix.Norms.L2Operator in
    (Finset.univ.sup' Finset.univ_nonempty fun A => ‖matrix_coordinate_cut S A‖) / ‖S‖
