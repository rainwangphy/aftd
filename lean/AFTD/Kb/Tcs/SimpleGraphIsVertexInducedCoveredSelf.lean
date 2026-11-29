import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsVertexInducedCovered

/-!
# simple_graph_is_vertex_induced_covered_self

Topic: graphs   Node: 618602233950

Provenance: helper lemma. arXiv:2611.32711

Every finite simple graph G is vertex induced G-covered: every vertex of G is contained in an induced subgraph isomorphic to G.
-/

/-- Every finite simple graph is vertex induced covered by itself. -/
theorem simple_graph_is_vertex_induced_covered_self {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    simple_graph_is_vertex_induced_covered G G := by
  intro v
  exact ⟨Finset.univ, Finset.mem_univ v, by rw [Finset.coe_univ]; exact ⟨G.induceUnivIso⟩⟩
