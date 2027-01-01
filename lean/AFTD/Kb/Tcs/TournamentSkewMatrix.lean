import AFTD.Prelude

/-!
# tournament_skew_matrix

Topic: graphs   Node: b53347a7125d

Provenance: formalization of a published result. Source: arXiv:2612.48747, Section 1 (Hermitian Spectra and Determinants of Tournaments)

The noncomputable tournament skew matrix has an implicit natural order n and one explicit input T of the bundled type Digraph (Fin n). Use classical decidability and Matrix.of to give a matrix in Matrix (Fin n) (Fin n) ℂ. Its entry at (i, j) is 0 if i = j. When i ≠ j the entry is 1 if the adjacency relation T.Adj i j holds, and -1 otherwise.
-/

open scoped Classical Matrix in
/-- The noncomputable skew-symmetric adjacency matrix of a tournament on Fin n over ℂ. -/
noncomputable def tournament_skew_matrix {n : ℕ} (T : Digraph (Fin n)) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if i = j then 0 else if T.Adj i j then 1 else -1
