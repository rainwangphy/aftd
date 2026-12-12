import AFTD.Prelude
import AFTD.Kb.Tcs.FEvenEdges

/-!
# even_subgraph_edges_bound_of_edges_le_vertices

Topic: graphs   Node: d03a2fabb5cc

Provenance: helper lemma. arXiv:2611.39564, Section 6

For any finite simple graph G with decidable adjacency on a finite vertex type V having at most as many edges as vertices (m ≤ n), and any real constant c ≥ 0, the inequality f_even_edges G ≥ c * (m - n) holds.
-/

/-- When m ≤ n, the inequality f_e^*(G) ≥ c * (m - n) holds for any c ≥ 0 because m - n ≤ 0 and f_e^*(G) ≥ 0. -/
theorem even_subgraph_edges_bound_of_edges_le_vertices {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.edgeFinset.card ≤ Fintype.card V) (c : ℝ) (hc : 0 ≤ c) : (f_even_edges G : ℝ) ≥ c * ((G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ)) := by
  have hm : (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) ≤ 0 := by
    have h' : (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h
    linarith
  have hc' : c * ((G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hc hm
  have hf : (0 : ℝ) ≤ (f_even_edges G : ℝ) := by positivity
  linarith
