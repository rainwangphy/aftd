import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkPendantRootHitBoth
import AFTD.Kb.Tcs.SimpleWalkPendantIntermediateAdditive
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# simple_walk_pendant_arm_hits_edge_monotone

Topic: graphs   Node: b3681835e269

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

On the same pendant path, every directed hitting time between arm vertices is nondecreasing in the edge count of the connected core.
-/

open Finset

theorem simple_walk_pendant_arm_hits_edge_monotone {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℕ) (G K : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel K.Adj] (r : V)
    (hg : G.Connected) (hk : K.Connected) (he : G.edgeFinset.card ≤ K.edgeFinset.card) (i j : Fin t) :
    simple_walk_mean_hit (tree_attach_pendant_path t G r) (.inl i) (.inl j) ≤
    simple_walk_mean_hit (tree_attach_pendant_path t K r) (.inl i) (.inl j) := by
  let H := simple_walk_mean_hit (tree_attach_pendant_path t G r)
  let H' := simple_walk_mean_hit (tree_attach_pendant_path t K r)
  change H _ _ ≤ H' _ _
  have e : (G.edgeFinset.card:ℚ) ≤ (K.edgeFinset.card:ℚ) := by exact_mod_cast he
  rcases le_total i.val j.val with h|h
  · have h₁ := (simple_walk_pendant_intermediate_additive t G r i j hg h).1
    have h₂ := (simple_walk_pendant_intermediate_additive t K r i j hk h).1
    rw [(simple_walk_pendant_root_hit_both t G r hg i).2,(simple_walk_pendant_root_hit_both t G r hg j).2] at h₁
    rw [(simple_walk_pendant_root_hit_both t K r hk i).2,(simple_walk_pendant_root_hit_both t K r hk j).2] at h₂
    have hh := mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ (j.val:ℚ)-i.val by exact sub_nonneg.mpr (by exact_mod_cast h))
    linarith only [h₁,h₂,hh]
  · have h₁ := (simple_walk_pendant_intermediate_additive t G r j i hg h).2
    have h₂ := (simple_walk_pendant_intermediate_additive t K r j i hk h).2
    rw [(simple_walk_pendant_root_hit_both t G r hg i).1,(simple_walk_pendant_root_hit_both t G r hg j).1] at h₁
    rw [(simple_walk_pendant_root_hit_both t K r hk i).1,(simple_walk_pendant_root_hit_both t K r hk j).1] at h₂
    linarith only [h₁,h₂]
