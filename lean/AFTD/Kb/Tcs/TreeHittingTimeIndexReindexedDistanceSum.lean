import AFTD.Prelude
import AFTD.Kb.Tcs.TreeHittingTimeIndexDistanceSum
import AFTD.Kb.Tcs.TreeHittingTimeIndex

/-!
# tree_hitting_time_index_reindexed_distance_sum

Topic: graphs   Node: 121b6dfebfc2

Provenance: helper lemma. For OP-2436, reindex the doubled distance formula.

For any equivalence onto the vertex set, the doubled hitting-time index formula can be summed over the source type.
-/

theorem tree_hitting_time_index_reindexed_distance_sum {U V : Type*} [Fintype U] [Fintype V] (G : SimpleGraph V) (e : U ≃ V) :
    let tr (u : U) := ∑ w : U, (G.dist (e w) (e u) : ℤ)
    2*tree_hitting_time_index G =
      ((Fintype.card U:ℤ)-1)*(∑ u, tr u) + ∑ u : U, ∑ v : U, |tr u-tr v| := by
  classical
  let t (v : V) := ∑ u : V, (G.dist u v : ℤ)
  have hr (u : U) : (∑ w : U, (G.dist (e w) (e u) : ℤ)) = t (e u) := e.sum_comp (fun w => (G.dist w (e u) : ℤ))
  simp only [hr]
  have hi := tree_hitting_time_index_distance_sum G
  change 2*tree_hitting_time_index G = ((Fintype.card V:ℤ)-1)*(∑ v,t v) + ∑ u, ∑ v, |t u-t v| at hi
  rw [hi,Fintype.card_congr e,e.sum_comp t]
  congr 1
  have inner (u : U) : (∑ v : U, |t (e u)-t (e v)|) = ∑ v : V, |t (e u)-t v| := e.sum_comp (fun v => |t (e u)-t v|)
  simp_rw [inner]
  exact (e.sum_comp (fun u => ∑ v : V, |t u-t v|)).symm
