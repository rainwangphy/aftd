import AFTD.Prelude
import AFTD.Kb.Tcs.GraphEdgeExpansion

/-!
# graph_edge_expansion_not_adj

Topic: graphs   Node: 07f07ccad946

Provenance: helper lemma. arXiv:2612.24884, Definition 1.3

In the edge-expansion of a simple graph G along vertices u and v, the original vertices u and v are not adjacent.
-/

/-- In the edge expansion of a graph along vertices u and v, u and v are no longer adjacent. -/
lemma graph_edge_expansion_not_adj {V : Type*} (G : SimpleGraph V) (u v : V) : ¬ (graph_edge_expansion G u v).Adj (Sum.inl u) (Sum.inl v) := by
  simp [graph_edge_expansion]
