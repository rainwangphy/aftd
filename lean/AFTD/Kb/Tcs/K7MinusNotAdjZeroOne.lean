import AFTD.Prelude
import AFTD.Kb.Tcs.K7Minus
import AFTD.Kb.Tcs.Trianglefree24GraphEveryArcDominated

/-!
# k7_minus_not_adj_zero_one

Topic: graphs   Node: 5810213c2e9d

Provenance: helper lemma. arXiv:2612.04223, Section 1

In K_7^-, vertices 0 and 1 are not adjacent.
-/

/-- The designated non-edge (0, 1) is not adjacent in K7^-. -/
theorem k7_minus_not_adj_zero_one : ¬ k7_minus.Adj (0 : Fin 7) (1 : Fin 7) := by first | exact trianglefree24_graph_every_arc_dominated | (apply trianglefree24_graph_every_arc_dominated <;> assumption) | (apply trianglefree24_graph_every_arc_dominated <;> simp_all) | simpa using trianglefree24_graph_every_arc_dominated | (simp only [k7_minus] at *; first | exact trianglefree24_graph_every_arc_dominated | (apply trianglefree24_graph_every_arc_dominated <;> assumption) | (apply trianglefree24_graph_every_arc_dominated <;> simp_all) | simpa using trianglefree24_graph_every_arc_dominated)
