import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RookBoardAltRel

/-!
# rookBoardReach

Topic: combinatorial_games   Node: 618d06deeda4

Provenance: helper lemma. step towards sum_color_cost_rook_graph_conjecture

A row or column of the rook board is reachable from the sub-board F (at level k) if it can be reached by an alternating walk `rookBoardAltRel` starting at a row whose F-degree is strictly less than k.
-/

/-- Alternating-reachability predicate on rows and columns of the rook board. -/
def rookBoardReach (m n : ℕ) (S F : Finset (Fin m × Fin n)) (k : ℕ) :
    (Fin m ⊕ Fin n) → Prop := fun v => ∃ i0 : Fin m, {p ∈ F | p.1 = i0}.card < k ∧
    Relation.ReflTransGen (rookBoardAltRel m n S F) (Sum.inl i0) v
