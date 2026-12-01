import AFTD.Prelude
import AFTD.Kb.Tcs.TreeHittingTimeIndex
import AFTD.Kb.Tcs.GraphHittingTimeIndexIso

/-!
# tree_hitting_time_index_of_iso

Topic: graphs   Node: 7643a488bb59

Provenance: helper lemma. arXiv:2611.34295 Sec. 1

For any finite vertex type V, any simple graph G on V, and any natural number n, if G is isomorphic to SimpleGraph.pathGraph n, then the hitting time index of G equals the hitting time index of SimpleGraph.pathGraph n.
-/

/-- Graph isomorphism to a path graph preserves the hitting time index. -/
theorem tree_hitting_time_index_of_iso {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) (e : G ≃g SimpleGraph.pathGraph n) : tree_hitting_time_index G = tree_hitting_time_index (SimpleGraph.pathGraph n) := by exact graph_hitting_time_index_iso e
