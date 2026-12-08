import AFTD.Prelude
import AFTD.Kb.Tcs.ThreeByThreeGrid
import AFTD.Kb.Physics.InstDecidableRelPathGraph
import AFTD.Kb.Tcs.Vertices

/-!
# op_2883_partial_three_by_three_grid_edge_card

Topic: combinatorics   Node: ea826a0394ce

Provenance: formalization of a published result. Source: arXiv:2612.02508, Section 1 and Theorem 1.3

The 3-by-3 square grid graph Γ_3 = P_3 □ P_3 has exactly 12 edges.
-/

open SimpleGraph

/-- Adjacency in the box product `G □ H` is decidable when both factors have decidable
equality and decidable adjacency. -/
instance op_2883_partial_three_by_three_grid_edge_card_decRel
    {α β : Type} [DecidableEq α] [DecidableEq β] {G : SimpleGraph α} {H : SimpleGraph β}
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G □ H).Adj :=
  fun _ _ => decidable_of_iff
    (G.Adj _ _ ∧ _ = _ ∨ H.Adj _ _ ∧ _ = _) SimpleGraph.boxProd_adj.symm

/-- The 3-by-3 square grid graph has 12 edges. -/
theorem op_2883_partial_three_by_three_grid_edge_card : Nat.card three_by_three_grid.edgeSet = 12 := by
  simp [three_by_three_grid]
  decide
