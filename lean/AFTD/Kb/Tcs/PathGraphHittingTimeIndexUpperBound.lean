import AFTD.Prelude
import AFTD.Kb.Tcs.TreeHittingTimeIndex
import AFTD.Kb.Tcs.PathGraphMaximalityHittingTimeIndex

/-!
# path_graph_hitting_time_index_upper_bound

Topic: graphs   Node: 2f702c68058a

Provenance: helper lemma. arXiv:2611.34295 Sec. 3

For any finite vertex type V with at least 2 vertices and any simple graph T on V that is a tree, the hitting time index of T is at most the hitting time index of SimpleGraph.pathGraph (Fintype.card V).
-/

/-- The hitting time index of any tree on n vertices is bounded above by that of the path graph P_n. -/
theorem path_graph_hitting_time_index_upper_bound {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) : tree_hitting_time_index T ≤ tree_hitting_time_index (SimpleGraph.pathGraph (Fintype.card V)) := (path_graph_maximality_hitting_time_index T hT hn).1
