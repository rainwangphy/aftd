import AFTD.Prelude
import AFTD.Kb.Tcs.TreeHittingTimeIndexDistanceSum
import AFTD.Kb.Tcs.TreeHittingTimeIndexReindexedDistanceSum
import AFTD.Kb.Tcs.TreeHittingTimeIndex
import AFTD.Kb.Tcs.G

/-!
# graph_hitting_time_index_iso

Topic: graphs   Node: b136375682f7

Provenance: helper lemma. Independent proof for the path-maximality problem OP-2436. Prior complete tree extremality result is Theorem 3 of https://doi.org/10.5281/zenodo.24574394 .

An isomorphism of finite simple graphs preserves the tree hitting-time index formula.
-/

namespace TreeIndexMatrix
private theorem iso_dist {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    (e : G ≃g H) (x y : U) : H.dist (e x) (e y) = G.dist x y := by
  by_cases hr : G.Reachable x y
  · have hr' := hr.map e.toHom
    obtain ⟨w,hw⟩ := hr.exists_walk_length_eq_dist
    obtain ⟨v,hv⟩ := hr'.exists_walk_length_eq_dist
    refine le_antisymm ?_ ?_
    · simpa [hw] using SimpleGraph.dist_le (w.map e.toHom)
    · simpa [hv] using SimpleGraph.dist_le (v.map e.symm.toHom)
  · have hr' : ¬H.Reachable (e x) (e y) := fun h => hr (by simpa using h.map e.symm.toHom)
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hr, SimpleGraph.dist_eq_zero_of_not_reachable hr']

end TreeIndexMatrix

theorem graph_hitting_time_index_iso {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph U} {H : SimpleGraph V} (e : G ≃g H) : tree_hitting_time_index G = tree_hitting_time_index H := by
  have h := tree_hitting_time_index_reindexed_distance_sum H e.toEquiv
  have hd (u v : U) : H.dist (e.toEquiv u) (e.toEquiv v) = G.dist u v := TreeIndexMatrix.iso_dist e u v
  simp only [hd] at h
  have hg := tree_hitting_time_index_distance_sum G
  dsimp only at h hg
  omega
