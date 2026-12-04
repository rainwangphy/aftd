import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkMeanHitEqOfLaplacian
import AFTD.Kb.Tcs.SimpleWalkPendantArmToCoreAdditive
import AFTD.Kb.Tcs.SimpleWalkPendantCoreToArmAdditive

/-!
# simple_walk_pendant_root_additive

Topic: graphs   Node: f833c011fb13

Provenance: helper lemma. Rooted pendant-path hitting-time reductions toward OP-2435, arXiv:2611.34295.

Between a vertex on a pendant path and any original vertex, each directed hitting time equals the sum of the two directed hitting times through the root.
-/

theorem simple_walk_pendant_root_additive
    {V : Type*} [Fintype V] (q : ℕ) (G : SimpleGraph V) (r v : V) (i : Fin q) (hc : G.Connected) :
    let H := simple_walk_mean_hit (tree_attach_pendant_path q G r)
    H (.inr v) (.inl i) = H (.inr v) (.inr r) + H (.inr r) (.inl i) ∧
    H (.inl i) (.inr v) = H (.inl i) (.inr r) + H (.inr r) (.inr v) := by
  exact ⟨simple_walk_pendant_core_to_arm_additive q G r v i hc, simple_walk_pendant_arm_to_core_additive q G r v i hc⟩
