import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkPendantRootProfile
import AFTD.Kb.Tcs.SimpleWalkPendantArmCommute
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# simple_walk_pendant_root_hit_both

Topic: graphs   Node: 84c14140c5c7

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

The two directed hitting times between the attachment root and a pendant vertex of depth d are d(2t−d) inward and d(2m+d) outward, where m is the old core size in edges.
-/

open Finset

theorem simple_walk_pendant_root_hit_both {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (hc : G.Connected) (i : Fin t) :
    let H := simple_walk_mean_hit (tree_attach_pendant_path t G r)
    let d := (i.val:ℚ)+1
    H (.inl i) (.inr r) = d*(2*(t:ℚ)-d) ∧ H (.inr r) (.inl i) = d*(2*(G.edgeFinset.card:ℚ)+d) := by
  have h₁ := simple_walk_pendant_root_profile t G r hc (.inl i)
  refine ⟨h₁,?_⟩
  have h₂ := simple_walk_pendant_arm_commute t G r i hc
  let H := simple_walk_mean_hit (tree_attach_pendant_path t G r)
  change H (.inl i) (.inr r) = ((i.val:ℚ)+1)*(2*(t:ℚ)-((i.val:ℚ)+1)) at h₁
  change H (.inl i) (.inr r)+H (.inr r) (.inl i) =
    2*((G.edgeFinset.card+t:ℕ):ℚ)*((i.val+1:ℕ):ℚ) at h₂
  simp only [Nat.cast_add,Nat.cast_one] at h₂
  change H (.inr r) (.inl i) = _
  linarith only [h₁,h₂]
