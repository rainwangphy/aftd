import AFTD.Prelude
import AFTD.Kb.Tcs.DegreeSevenQuotientVertex
import AFTD.Kb.Tcs.DegreeSevenQuotientGraph

/-!
# degree_seven_quotient_graph_adj_v

Topic: graphs   Node: b92a83d8ae1b

Provenance: helper lemma. arXiv:2612.04223 Lemma A.1

In the degree-seven quotient graph degree_seven_quotient_graph R c_neighbors, vertex v is adjacent to every vertex r i of R.
-/

/-- Sanity check: vertex v is adjacent to every vertex of R in the quotient graph. -/
theorem degree_seven_quotient_graph_adj_v (R : SimpleGraph (Fin 7)) (c_neighbors : Finset (Fin 7)) (i : Fin 7) : (degree_seven_quotient_graph R c_neighbors).Adj .v (.r i) := by
  rw [degree_seven_quotient_graph, SimpleGraph.fromRel_adj]
  exact ⟨DegreeSevenQuotientVertex.noConfusion, Or.inl trivial⟩
