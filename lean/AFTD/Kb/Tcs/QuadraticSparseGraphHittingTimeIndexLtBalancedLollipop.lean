import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkNearHalfLollipopLower
import AFTD.Kb.Tcs.SimpleWalkIndexLeEdgesMulOrderCube

/-!
# quadratic_sparse_graph_hitting_time_index_lt_balanced_lollipop

Topic: graphs   Node: d50b0e93f8de

Provenance: helper lemma. Edge-density reduction toward OP-2435, arXiv:2611.34295, Section 3.

If n is at least 8, then every connected n-vertex graph with at most 3n²/1024 edges has smaller hitting-time index than the lollipop formed from a clique of floor(n/2) vertices and a pendant path of the remaining vertices.
-/

theorem quadratic_sparse_graph_hitting_time_index_lt_balanced_lollipop
    (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 8 ≤ n) (hc : G.Connected) (hm : 1024*G.edgeFinset.card ≤ 3*n^2) :
    simple_walk_hitting_time_index G <
      simple_walk_hitting_time_index
        (tree_attach_pendant_path (n-n/2)
          (⊤ : SimpleGraph (Fin ((n/2-1)+1))) 0) := by
  have hlow := simple_walk_near_half_lollipop_lower n ((n/2-1)+1) (n-n/2) 0 hn (by omega) (by omega) (by omega)
  have hu := simple_walk_index_le_edges_mul_order_cube G hc
  rw [Fintype.card_fin] at hu
  have hm' : 1024*(G.edgeFinset.card : ℚ) ≤ 3*(n : ℚ)^2 := by exact_mod_cast hm
  have bound := mul_le_mul_of_nonneg_right hm' (show 0 ≤ (n : ℚ)^3 by positivity)
  have hn' : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  linarith only [hlow,hu,bound,pow_pos hn' 5]
