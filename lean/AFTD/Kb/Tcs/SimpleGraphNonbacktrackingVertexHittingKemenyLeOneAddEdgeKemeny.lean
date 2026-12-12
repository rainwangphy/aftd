import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingVertexHittingKemenyConstant
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingEdgeKemenyConstant
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingDartReachable
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingVertexHittingKemenyLeOneAddEdgeKemenyOfReachable

/-!
# simple_graph_nonbacktracking_vertex_hitting_kemeny_le_one_add_edge_kemeny

Topic: graphs   Node: 7ded9926b8f2

Provenance: formalization of a published result. Source: arXiv:2612.12817 Lemma 3.5. 'Admissible' (finite, connected, simple, minimum degree at least 2, not a cycle) is written with 'not a cycle' as 'not 2-regular', which is the same for a finite connected graph; the two constants are the knowledge-base definitions (Eq. (2.4), (2.5), with M_V^nb given by the first-step formula (3.6)).

Let G be a simple graph on a finite vertex type V (V : Type*, [Fintype V]) with decidable adjacency ([DecidableRel G.Adj]). Suppose G is connected (G.Connected), every vertex has degree at least 2 (∀ v, 2 ≤ G.degree v), and G is not 2-regular (¬ G.IsRegularOfDegree 2; for a finite connected graph this says that G is not a cycle). Then the vertex first-hitting-time nonbacktracking Kemeny constant is at most one plus the directed-edge nonbacktracking Kemeny constant: simple_graph_nonbacktracking_vertex_hitting_kemeny_constant G ≤ 1 + simple_graph_nonbacktracking_edge_kemeny_constant G.
-/

theorem simple_graph_nonbacktracking_vertex_hitting_kemeny_le_one_add_edge_kemeny {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hd : ∀ v : V, 2 ≤ G.degree v) (h3 : ¬ G.IsRegularOfDegree 2) :
    simple_graph_nonbacktracking_vertex_hitting_kemeny_constant G ≤ 1 + simple_graph_nonbacktracking_edge_kemeny_constant G := by
  have h3' : ∃ v : V, 3 ≤ G.degree v := by
    by_contra hno
    apply h3
    intro v
    have h1 := hd v
    have h2 : ¬ 3 ≤ G.degree v := fun h => hno ⟨v, h⟩
    omega
  exact simple_graph_nonbacktracking_vertex_hitting_kemeny_le_one_add_edge_kemeny_of_reachable G hd
    (fun e f => simple_graph_nonbacktracking_dart_reachable G hc hd h3' e f)
