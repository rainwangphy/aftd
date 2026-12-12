import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphVertexNonbacktrackingHittingMatrix
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingSubsetHittingTime

/-!
# simple_graph_vertex_nonbacktracking_hitting_matrix_self

Topic: graphs   Node: e671e55992c7

Provenance: helper lemma. Sanity lemma for simple_graph_vertex_nonbacktracking_hitting_matrix (arXiv:2612.12817 Section 2.1: M_V^nb(u,u) = 0).

For a finite simple graph G with decidable adjacency and every vertex u, simple_graph_vertex_nonbacktracking_hitting_matrix G u u = 0.
-/

theorem simple_graph_vertex_nonbacktracking_hitting_matrix_self {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    simple_graph_vertex_nonbacktracking_hitting_matrix G u u = 0 := by
  simp [simple_graph_vertex_nonbacktracking_hitting_matrix]
