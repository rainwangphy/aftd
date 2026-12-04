import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHitIso
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_hitting_time_index_iso

Topic: graphs   Node: 9194f7c507f3

Provenance: helper lemma. step towards lollipop_maximizes_hitting_time_index

If e : G ≃g G' is an isomorphism of finite simple graphs then simple_walk_hitting_time_index G = simple_walk_hitting_time_index G'.
-/

/-- The hitting-time index is invariant under graph isomorphism. -/
theorem simple_walk_hitting_time_index_iso {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (G' : SimpleGraph W) (e : G ≃g G') :
    simple_walk_hitting_time_index G = simple_walk_hitting_time_index G' := by
  classical
  unfold simple_walk_hitting_time_index
  congr 1
  rw [← e.toEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← e.toEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro v hv
  change max (simple_walk_mean_hit G u v) (simple_walk_mean_hit G v u) =
    max (simple_walk_mean_hit G' (e u) (e v)) (simple_walk_mean_hit G' (e v) (e u))
  rw [← simple_walk_mean_hit_iso G G' e u v, ← simple_walk_mean_hit_iso G G' e v u]
