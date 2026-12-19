import AFTD.Prelude
import AFTD.Kb.Tcs.MatrixRowSubsetCols

/-!
# matrix_row_subset_cols_empty

Topic: combinatorics   Node: cb8dbf7745e3

Provenance: helper lemma. folklore

For any matrix A, the set of columns containing a nonzero entry in an empty subset of rows is empty.
-/

/-- The column support of an empty set of rows is empty. -/
theorem matrix_row_subset_cols_empty {m n R : Type*} [Fintype n] [Zero R]
    (A : Matrix m n R) : matrix_row_subset_cols A ∅ = ∅ := by
  simp [matrix_row_subset_cols]
