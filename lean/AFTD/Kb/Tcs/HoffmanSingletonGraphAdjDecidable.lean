import AFTD.Prelude
import AFTD.Kb.Tcs.HoffmanSingletonGraph

/-!
# hoffman_singleton_graph_adj_decidable

Topic: graphs   Node: d053c977a934

Provenance: helper lemma. step towards op_3874_hoffman_singleton_neighbor_locating_six

Adjacency in the Hoffman-Singleton graph is decidable.
-/

/-- Adjacency in the Hoffman-Singleton graph is decidable. -/
instance hoffman_singleton_graph_adj_decidable :
  DecidableRel hoffman_singleton_graph.Adj := by
  intro x y
  dsimp [hoffman_singleton_graph, SimpleGraph.fromRel]
  rcases x with ⟨x1, x2⟩ | ⟨m1, b1⟩ <;> rcases y with ⟨y1, y2⟩ | ⟨m2, b2⟩ <;> dsimp <;> infer_instance
