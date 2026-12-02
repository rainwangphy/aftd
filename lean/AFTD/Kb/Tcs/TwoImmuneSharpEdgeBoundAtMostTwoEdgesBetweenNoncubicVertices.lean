import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostThreeEdgesBetweenNoncubicVertices

/-!
# two_immune_sharp_edge_bound_at_most_two_edges_between_noncubic_vertices

Topic: graphs   Node: 2e4961317566

Provenance: helper lemma. Open bottleneck for the mixed-incidence argument toward arXiv:2611.26556 Question 1; computational experiments 47125 and 47128.

A finite simple 2-immune graph on at least five vertices satisfies 7|E| ≥ 15(|V|−1) if at most two edges join pairs of noncubic vertices.
-/

open scoped Classical in
/-- The next mixed-incidence test permits two edges amid the noncubic centers. -/
theorem two_immune_sharp_edge_bound_at_most_two_edges_between_noncubic_vertices
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (few : (G.between {v | G.degree v ≠ 3} {v | G.degree v ≠ 3}).edgeFinset.card ≤ 2) :
    15*(Fintype.card V-1) ≤ 7*G.edgeFinset.card := by
  exact two_immune_sharp_edge_bound_at_most_three_edges_between_noncubic_vertices G imm hn (few.trans (by decide))
