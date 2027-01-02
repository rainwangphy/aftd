import AFTD.Prelude
import AFTD.Kb.Tcs.SubdivisionGraph
import AFTD.Kb.Tcs.SimpleGraphWalkCount
import AFTD.Kb.Tcs.SimpleGraphWalkCountZero

/-!
# subdivision_graph_walk_count_zero

Topic: graphs   Node: 14a940239ab3

Provenance: helper lemma. arXiv:2612.49979, Section 1 and Equation (5)

For any finite simple graph G, the total number of walks of length 0 in the subdivision graph S_G equals the sum of the number of vertices and the number of edges of G.
-/

open Classical in
/-- The number of walks of length 0 in a subdivision graph equals the number of vertices. -/
theorem subdivision_graph_walk_count_zero
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    simple_graph_walk_count (subdivision_graph G) 0 =
      Fintype.card V + Fintype.card G.edgeSet := by
  rw [simple_graph_walk_count_zero, Fintype.card_sum]
