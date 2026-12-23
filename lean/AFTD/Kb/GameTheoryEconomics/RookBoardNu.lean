import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RookBoardDegLe

/-!
# rookBoardNu

Topic: combinatorial_games   Node: 233be20d2dbf

Provenance: helper lemma. step towards sum_color_cost_box_prod_complete_graphs

nu_k(S) is the maximum number of cells in a sub-board of S whose row- and column-degrees are all at most k.
-/

open Classical in
/-- The maximum size of a degree-k sub-board of S. -/
noncomputable def rookBoardNu (m n : ℕ) (S : Finset (Fin m × Fin n)) (k : ℕ) : ℕ := (S.powerset.filter (fun F => rookBoardDegLe F k)).sup Finset.card
