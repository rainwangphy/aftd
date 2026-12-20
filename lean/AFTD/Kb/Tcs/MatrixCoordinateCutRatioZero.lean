import AFTD.Prelude
import AFTD.Kb.Tcs.MatrixCoordinateCutRatio
import AFTD.Kb.Tcs.MatrixCoordinateCut

/-!
# matrix_coordinate_cut_ratio_zero

Topic: quantum   Node: 9a96ad2837f9

Provenance: helper lemma. Auxiliary result for the coherence and coordinate cut comparison in OP-4063.

The coordinate cut ratio of the zero matrix is zero in every dimension.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

theorem matrix_coordinate_cut_ratio_zero (n : ℕ) :
    matrix_coordinate_cut_ratio (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  simp [matrix_coordinate_cut_ratio]
