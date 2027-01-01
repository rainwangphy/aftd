import AFTD.Prelude
import AFTD.Kb.Tcs.BookGraph
import AFTD.Kb.Tcs.SimpleGraphRamseyProperty

/-!
# op_4828_lower_bound_of_avoiding_graph

Topic: combinatorics   Node: b04955a572b7

Provenance: helper lemma. arXiv:2612.48612 Sec. 7 -- Exact book Ramsey numbers from two-block constructions and the consecutive cases through n=75

If there exists a simple graph G on 302 vertices such that G does not contain the book graph B_75 and its complement does not contain B_76, then the two-color Ramsey property for (B_75, B_76) fails on 302 vertices.
-/

/-- A graph on 302 vertices containing neither red B_75 nor blue B_76 witnesses the failure of the Ramsey property. -/
theorem op_4828_lower_bound_of_avoiding_graph
    (G : SimpleGraph (Fin 302))
    (h75 : ¬ (book_graph 75).IsContained G)
    (h76 : ¬ (book_graph 76).IsContained Gᶜ) :
    ¬ simple_graph_ramsey_property (book_graph 75) (book_graph 76) 302 := by
  intro h
  rcases h G with h1 | h2
  · exact h75 h1
  · exact h76 h2
