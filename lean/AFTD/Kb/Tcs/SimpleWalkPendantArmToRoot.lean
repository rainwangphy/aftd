import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkMeanHitEqOfLaplacian
import AFTD.Kb.Tcs.SimpleWalkPendantRootProfile

/-!
# simple_walk_pendant_arm_to_root

Topic: graphs   Node: 1b8f1308a319

Provenance: helper lemma. Rooted pendant-path hitting-time reductions toward OP-2435, arXiv:2611.34295.

From the vertex at depth i+1 on a q-edge pendant path, the mean hitting time of the root is (i+1)(2q−i−1).
-/

theorem simple_walk_pendant_arm_to_root
    {V : Type*} [Fintype V] (q : ℕ) (G : SimpleGraph V) (r : V) (i : Fin q) (hc : G.Connected) :
    simple_walk_mean_hit (tree_attach_pendant_path q G r) (.inl i) (.inr r) =
      (((i.val+1 : ℕ) : ℚ)*((2*q-(i.val+1) : ℕ) : ℚ)) := by
  have h := simple_walk_pendant_root_profile q G r hc (.inl i)
  have hi : i.val+1 ≤ 2*q := by have := i.isLt; omega
  rw [h]
  rw [Nat.cast_sub hi]
  push_cast
  ring
