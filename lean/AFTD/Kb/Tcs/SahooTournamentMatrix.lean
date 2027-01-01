import AFTD.Prelude

/-!
# sahoo_tournament_matrix

Topic: graphs   Node: 34b1eceb3b8d

Provenance: formalization of a published result. Source: Gopinath Sahoo, Hermitian Spectra and Determinants of Tournaments, arXiv:2612.48747, Sections 1–2, definition of A(T).

The noncomputable Sahoo tournament matrix has an implicit natural order n and one explicit input T of the bundled type Digraph (Fin n). No tournament hypothesis or decidability parameter is needed. Use classical decidability and Matrix.of to give a matrix in Matrix (Fin n) (Fin n) ℂ. Its entry at i,j is 0 if i = j. When i ≠ j the entry is 1 + Complex.I if the adjacency relation T.Adj i j holds, and 1 − Complex.I otherwise.
-/

open scoped Classical in
noncomputable def sahoo_tournament_matrix {n : ℕ} (T : Digraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i = j then 0 else
    if T.Adj i j then 1 + Complex.I else 1 - Complex.I
