import AFTD.Prelude
import AFTD.Kb.Tcs.EdgeWeightedGraph
import AFTD.Kb.Tcs.IsTSpanner
import AFTD.Kb.Tcs.IsRatioConvexCluster

/-!
# cluster_ratio_convex_of_spanner

Topic: approximation   Node: 94a53e04ee23

Provenance: helper lemma. arXiv:2611.30875 Theorem 4.3 proof

For an arbitrary vertex type V, if G_t is a t-spanner of an edge-weighted graph G (is_t_spanner G_t G t) and C is an alpha-ratio-convex cluster in G_t with alpha nonnegative, then C is a (t * alpha)-ratio-convex cluster in G.
-/

/-- A cluster that is α-ratio-convex in a t-spanner G_t is (t * α)-ratio-convex in G. -/
theorem cluster_ratio_convex_of_spanner {V : Type*}
    (G G_t : EdgeWeightedGraph V) (t α : ℝ) (C : Set V)
    (h_spanner : is_t_spanner G_t G t)
    (h_nonneg : 0 ≤ α)
    (h_cluster : is_ratio_convex_cluster G_t α C) :
    is_ratio_convex_cluster G (t * α) C := by
  intro u hu v hv
  rcases h_spanner with ⟨-, h_dist_spanner, h_ind_le⟩
  have h1 : G.inducedDist C u v ≤ G_t.inducedDist C u v := h_ind_le C u v hu hv
  have h2 : G_t.inducedDist C u v ≤ α * G_t.dist u v := h_cluster u hu v hv
  have h3 : G_t.dist u v ≤ t * G.dist u v := h_dist_spanner u v
  have h4 : α * G_t.dist u v ≤ α * (t * G.dist u v) := mul_le_mul_of_nonneg_left h3 h_nonneg
  have h5 : α * (t * G.dist u v) = (t * α) * G.dist u v := by ring
  linarith
