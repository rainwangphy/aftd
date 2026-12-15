import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkMeanHitEqOfLaplacian
import AFTD.Kb.Tcs.TreeAttachPendantPathsSwapIso
import AFTD.Kb.Tcs.SimpleWalkPendantMergeCoreInvariantPositive
import AFTD.Kb.Tcs.SimpleWalkMeanHitIso
import AFTD.Kb.Tcs.G

/-!
# simple_walk_pendant_merge_core_invariant

Topic: graphs   Node: cbb912e61705

Provenance: helper lemma. Rooted pendant-path hitting-time reductions toward OP-2435, arXiv:2611.34295.

For every two original core vertices, both directed hitting times are unchanged when two pendant paths at the same root are replaced by one path with their combined length.
-/

/-- A path of length 0 attached to a graph is isomorphic to the graph itself. -/
def simple_walk_pendant_merge_core_invariant_zero_iso {C : Type*} (G : SimpleGraph C) (r : C) :
    tree_attach_pendant_path 0 G r ≃g G where
  toEquiv := {
    toFun := fun
      | .inl i => Fin.elim0 i
      | .inr v => v
    invFun := fun v => .inr v
    left_inv := fun
      | .inl i => Fin.elim0 i
      | .inr v => rfl
    right_inv := fun v => rfl
  }
  map_rel_iff' := by
    rintro (i | u) (j | v)
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 j
    · rfl

theorem simple_walk_pendant_merge_core_invariant
    {V : Type*} [Fintype V] (a b : ℕ) (G : SimpleGraph V) (r u v : V) (hc : G.Connected) :
    simple_walk_mean_hit
      (tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r))
      (.inr (.inr u)) (.inr (.inr v)) =
    simple_walk_mean_hit (tree_attach_pendant_path (a+b) G r) (.inr u) (.inr v) := by
  rcases a.eq_zero_or_pos with rfl | ha
  · rw [Nat.zero_add]
    exact simple_walk_mean_hit_iso
      (tree_attach_pendant_path 0 (tree_attach_pendant_path b G r) (.inr r))
      (tree_attach_pendant_path b G r)
      (simple_walk_pendant_merge_core_invariant_zero_iso (tree_attach_pendant_path b G r) (.inr r))
      (.inr (.inr u)) (.inr (.inr v))
  · rcases b.eq_zero_or_pos with rfl | hb
    · have hswap := simple_walk_mean_hit_iso
        (tree_attach_pendant_path a (tree_attach_pendant_path 0 G r) (.inr r))
        (tree_attach_pendant_path 0 (tree_attach_pendant_path a G r) (.inr r))
        (tree_attach_pendant_paths_swap_iso a 0 G r)
        (.inr (.inr u)) (.inr (.inr v))
      change simple_walk_mean_hit (tree_attach_pendant_path a (tree_attach_pendant_path 0 G r) (.inr r))
        (.inr (.inr u)) (.inr (.inr v)) =
        simple_walk_mean_hit (tree_attach_pendant_path 0 (tree_attach_pendant_path a G r) (.inr r))
        (.inr (.inr u)) (.inr (.inr v)) at hswap
      rw [hswap]
      exact simple_walk_mean_hit_iso
        (tree_attach_pendant_path 0 (tree_attach_pendant_path a G r) (.inr r))
        (tree_attach_pendant_path a G r)
        (simple_walk_pendant_merge_core_invariant_zero_iso (tree_attach_pendant_path a G r) (.inr r))
        (.inr (.inr u)) (.inr (.inr v))
    · exact simple_walk_pendant_merge_core_invariant_positive a b G r u v ha hb hc
