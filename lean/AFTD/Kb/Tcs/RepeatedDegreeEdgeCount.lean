import AFTD.Prelude

/-!
# repeated_degree_edge_count

Topic: graphs   Node: a38ddb692591

Provenance: formalization of a published result. Source: arXiv:2612.16388, Section 1, equation for R(G)

The number of edges in a finite simple graph whose endpoints have equal degrees.
-/

/-- Number of edges in a graph joining vertices of equal degree. -/
noncomputable def repeated_degree_edge_count {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := open scoped Classical in
  (G.edgeFinset.filter (Sym2.lift ⟨fun u v => G.degree u = G.degree v, fun _ _ => propext eq_comm⟩)).card
