import AFTD.Prelude
import AFTD.Kb.Tcs.DuplicateLastRowCol
import AFTD.Kb.Optimization.OneMemPosDiagMatrices

/-!
# duplicate_last_row_col_apply_last

Topic: combinatorics   Node: 1c8db016c572

Provenance: helper lemma. arXiv:2612.38194 Section 4

The bottom-right entry of duplicate_last_row_col m P equals the bottom-right entry of P.
-/

/-- Evaluating the duplicated matrix at the bottom-right entry gives the bottom-right entry of the original matrix. -/
lemma duplicate_last_row_col_apply_last (m : ℕ) (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    duplicate_last_row_col m P (Fin.last (m + 1)) (Fin.last (m + 1)) = P (Fin.last m) (Fin.last m) := by first | exact one_mem_pos_diag_matrices | (apply one_mem_pos_diag_matrices <;> assumption) | (apply one_mem_pos_diag_matrices <;> simp_all) | simpa using one_mem_pos_diag_matrices | (simp only [duplicate_last_row_col] at *; first | exact one_mem_pos_diag_matrices | (apply one_mem_pos_diag_matrices <;> assumption) | (apply one_mem_pos_diag_matrices <;> simp_all) | simpa using one_mem_pos_diag_matrices)
