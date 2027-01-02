import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphWalkCount

/-!
# simple_graph_walk_count_zero

Topic: graphs   Node: 7a02c36ecffe

Provenance: helper lemma. arXiv:2612.49979, Section 1

For any finite simple graph G, the total number of walks of length 0 in G equals the number of vertices of G.
-/

/-- The number of walks of length 0 in a finite graph G is the number of vertices |V(G)|. -/
theorem simple_graph_walk_count_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    simple_graph_walk_count G 0 = Fintype.card V := by
  dsimp [simple_graph_walk_count]
  simp only [pow_zero, Matrix.one_apply]
  simp
