import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RookBoardAltRel

/-!
# RookBoardAltWalk

Topic: combinatorial_games   Node: 991a62e1a45c

Provenance: helper lemma. step towards sum_color_cost_rook_graph_conjecture

A witness list for an alternating walk: consecutive entries alternate row/column, a row-to-column step uses a cell of S \ F, a column-to-row step uses a cell of F, and a walk may end at any single vertex.
-/

/-- Alternating walks (as explicit vertex lists) on the bipartite incidence graph of the rook board. -/
def RookBoardAltWalk (m n : ℕ) (S F : Finset (Fin m × Fin n)) :
    List (Fin m ⊕ Fin n) → Prop := fun l => match l with
    | Sum.inl i :: Sum.inr j :: rest =>
        (i, j) ∈ S ∧ (i, j) ∉ F ∧ RookBoardAltWalk m n S F (Sum.inr j :: rest)
    | Sum.inr j :: Sum.inl i :: rest =>
        (i, j) ∈ F ∧ RookBoardAltWalk m n S F (Sum.inl i :: rest)
    | [_] => True
    | _ => False
