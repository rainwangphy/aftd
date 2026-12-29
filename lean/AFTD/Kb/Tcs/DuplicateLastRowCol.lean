import AFTD.Prelude

/-!
# duplicate_last_row_col

Topic: combinatorics   Node: e4d72f213b5a

Provenance: formalization of a published result. Source: arXiv:2612.38194 Section 4

Given a natural number m and an (m+1) x (m+1) real matrix P, duplicate_last_row_col m P is the (m+2) x (m+2) real matrix obtained by repeating the last row and column of P, defined as the submatrix of P with reindexing function Fin.snoc id (Fin.last m) on rows and columns.
-/

/-- The matrix obtained by duplicating the last row and column of an (m+1) x (m+1) real matrix P. -/
def duplicate_last_row_col (m : ℕ) (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := P.submatrix (Fin.snoc id (Fin.last m)) (Fin.snoc id (Fin.last m))
