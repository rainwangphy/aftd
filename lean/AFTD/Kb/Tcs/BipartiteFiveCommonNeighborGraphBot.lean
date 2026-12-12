import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteFiveCommonNeighborGraph

/-!
# bipartite_five_common_neighbor_graph_bot

Topic: graphs   Node: 352874d62c49

Provenance: helper lemma. folklore

For finite types $H$ and $L$, the bipartite five-common-neighbor graph of the empty graph on $H \oplus L$ is the empty graph on $H$.
-/

open scoped Classical in
/-- The five-common-neighbor graph of the empty graph is empty. -/
theorem bipartite_five_common_neighbor_graph_bot {H L : Type*} [Fintype H] [Fintype L] :
    bipartite_five_common_neighbor_graph (⊥ : SimpleGraph (H ⊕ L)) = ⊥ := by
  simp [bipartite_five_common_neighbor_graph]
  ext u v
  simp
