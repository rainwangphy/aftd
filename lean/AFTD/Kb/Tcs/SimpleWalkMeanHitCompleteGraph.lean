import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHitEqOfLaplacian
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.SimpleWalkPendantRootProfile
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkLollipopCoreProfile

/-!
# simple_walk_mean_hit_complete_graph

Topic: graphs   Node: edda2d46611f

Provenance: helper lemma. step towards lollipop_maximizes_hitting_time_index

For the complete graph on Fin n and vertices u ≠ t, simple_walk_mean_hit (⊤ : SimpleGraph (Fin n)) u t = n − 1.
-/

/-- In the complete graph on n vertices every mean hitting time between distinct vertices equals n − 1. -/
theorem simple_walk_mean_hit_complete_graph (n : ℕ) (t u : Fin n) (h : u ≠ t) :
    simple_walk_mean_hit (⊤ : SimpleGraph (Fin n)) u t = (n : ℚ) - 1 := by
  letI : Nonempty (Fin n) := ⟨t⟩
  have a := simple_walk_lollipop_core_profile n 1 t u t (by decide)
  have b := simple_walk_pendant_root_profile 1 (⊤ : SimpleGraph (Fin n)) t SimpleGraph.connected_top (.inr u)
  dsimp only at a b
  rw [← b,a]; simp [h]
