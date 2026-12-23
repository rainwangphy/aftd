import AFTD.Prelude

/-!
# rookBoardAltRel

Topic: combinatorial_games   Node: 2c8b63a717f9

Provenance: helper lemma. step towards sum_color_cost_rook_graph_conjecture

The one-step alternating relation used for the augmenting-path proof of b-matching duality on the rook board: relative to a sub-board F of S, a row may step to a column through a cell of S \ F, and a column may step back to a row through a cell of F.
-/

/-- Alternating one-step relation on rows and columns of the rook board relative to a sub-board F. -/
def rookBoardAltRel (m n : ℕ) (S F : Finset (Fin m × Fin n)) :
    (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → Prop := fun v w => match v, w with
    | Sum.inl i, Sum.inr j => (i, j) ∈ S ∧ (i, j) ∉ F
    | Sum.inr j, Sum.inl i => (i, j) ∈ F
    | _, _ => False
