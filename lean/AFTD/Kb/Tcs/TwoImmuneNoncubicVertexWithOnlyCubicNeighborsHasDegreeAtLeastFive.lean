import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneFourVertexHasAtMostOneCubicNeighborOfIndependentNeighbors
import AFTD.Kb.Tcs.TwoImmuneEdgeHighDegreeEndpoint
import AFTD.Kb.Tcs.TwoImmuneMinDegreeGeThree
import AFTD.Kb.Tcs.GraphIsDImmune

/-!
# two_immune_noncubic_vertex_with_only_cubic_neighbors_has_degree_at_least_five

Topic: graphs   Node: 0f2b5b22af85

Provenance: helper lemma.

In a 2-immune graph of order at least five, a noncubic vertex all of whose neighbors are cubic has degree at least five.
-/

open scoped Classical in
theorem two_immune_noncubic_vertex_with_only_cubic_neighbors_has_degree_at_least_five {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V) (v : V) (nc : G.degree v ≠ 3) (neighbors : ∀ u, G.Adj v u → G.degree u = 3) : 5 ≤ G.degree v := by
  have h3 : 3 ≤ G.degree v := two_immune_min_degree_ge_three G imm (by omega) v
  by_contra h
  have hv : G.degree v = 4 := by omega
  have ht : ∀ x y, G.Adj v x → G.Adj v y → ¬ G.Adj x y := by
    intro x y hx hy hxy
    have h4 := two_immune_edge_high_degree_endpoint G imm hxy
    rw [neighbors x hx, neighbors y hy] at h4
    omega
  have hcard :=
    two_immune_four_vertex_has_at_most_one_cubic_neighbor_of_independent_neighbors G imm
      (by omega) v hv ht
  have hfilt : ((G.neighborFinset v).filter (fun x => G.degree x = 3)).card = 4 := by
    rw [Finset.filter_true_of_mem]
    · rw [SimpleGraph.card_neighborFinset_eq_degree, hv]
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      exact neighbors x hx
  omega
