import AFTD.Prelude

/-!
# rookBoardDegLe

Topic: combinatorial_games   Node: ee7a45e7e4e4

Provenance: helper lemma. step towards sum_color_cost_box_prod_complete_graphs

A sub-board F of the m-by-n rook board has all row-degrees and all column-degrees at most k: for every row i there are at most k cells of F in row i, and for every column j at most k cells of F in column j.
-/

/-- A sub-board F ⊆ Fin m × Fin n has all row-degrees and column-degrees at most k. -/
def rookBoardDegLe {m n : ℕ} (F : Finset (Fin m × Fin n)) (k : ℕ) : Prop := (∀ i : Fin m, (F.filter (fun p => p.1 = i)).card ≤ k) ∧
  (∀ j : Fin n, (F.filter (fun p => p.2 = j)).card ≤ k)
