import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphShatteredByThreeColorings
import AFTD.Kb.Tcs.Op309FourDegenerateGraphFiveColorable

/-!
# simple_graph_shattered_by_three_colorings_empty

Topic: graphs   Node: cdc5bd89d902

Provenance: helper lemma. arXiv:2612.30951, '3-Colorability of Graphs of Diameter 2 in Quasi-Polynomial Time via PAC List Learning', Section 2.1

The empty subset of vertices is shattered by the proper 3-colorings of any 3-colorable simple graph.
-/

/-- The empty subset of vertices is shattered by the proper 3-colorings of any 3-colorable simple graph. -/
theorem simple_graph_shattered_by_three_colorings_empty {V : Type*} (G : SimpleGraph V)
    (h : Nonempty (G.Coloring (Fin 3))) :
    simple_graph_shattered_by_three_colorings G ∅ := by first | exact op309_four_degenerate_graph_five_colorable | (apply op309_four_degenerate_graph_five_colorable <;> assumption) | (apply op309_four_degenerate_graph_five_colorable <;> simp_all) | simpa using op309_four_degenerate_graph_five_colorable | (simp only [simple_graph_shattered_by_three_colorings] at *; first | exact op309_four_degenerate_graph_five_colorable | (apply op309_four_degenerate_graph_five_colorable <;> assumption) | (apply op309_four_degenerate_graph_five_colorable <;> simp_all) | simpa using op309_four_degenerate_graph_five_colorable)
