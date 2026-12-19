import AFTD.Prelude
import AFTD.Kb.Tcs.MatrixRowSubsetCols

/-!
# matrix_row_subset_cols_mono

Topic: combinatorics   Node: 42dfcc1596b4

Provenance: helper lemma. folklore

For any matrix A and subsets of rows S ⊆ T, the set of columns containing a nonzero entry in S is a subset of the set of columns containing a nonzero entry in T.
-/

/-- The column support of row subsets is monotone with respect to inclusion. -/
theorem matrix_row_subset_cols_mono {m n R : Type*} [Fintype n] [Zero R]
    (A : Matrix m n R) {S T : Finset m} (hST : S ⊆ T) :
    matrix_row_subset_cols A S ⊆ matrix_row_subset_cols A T := by
  intro j hj
  simp only [matrix_row_subset_cols, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  rcases hj with ⟨i, hiS, hA⟩
  exact ⟨i, hST hiS, hA⟩
