import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.SimpleWalkPendantSpliceIndexDecomposition
import AFTD.Kb.Tcs.TreeAttachPendantPathsSwapIso
import AFTD.Kb.Tcs.IsUnicyclic
import AFTD.Kb.Tcs.UnicyclicPrescribedMergeSevenVertexCounterexample

/-!
# not_simple_walk_unicyclic_two_pendant_arm_merge_le

Topic: graphs   Node: fcb9199c887c

Provenance: original. Related work: refutes `simple_walk_unicyclic_two_pendant_arm_merge_le`

The statement `simple_walk_unicyclic_two_pendant_arm_merge_le` is false: A five-vertex triangle core with two additional leaves has a seven-vertex split of index 1078/3, exceeding the prescribed joined index 1060/3.
-/

theorem not_simple_walk_unicyclic_two_pendant_arm_merge_le : ¬ (∀ (p a b : ℕ) (H : SimpleGraph (Fin p)) (r s : Fin p)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hH : is_unicyclic H), simple_walk_hitting_time_index
        (tree_attach_pendant_path b (tree_attach_pendant_path a H r) (.inr s)) ≤
      simple_walk_hitting_time_index (tree_attach_pendant_path (a + b) H s)) := by
  intro hall
  obtain ⟨H,r,s,hH,hS,hJ⟩ := unicyclic_prescribed_merge_seven_vertex_counterexample
  have bad := hall 5 1 1 H r s (by decide) (by decide) hH
  change simple_walk_hitting_time_index (tree_attach_pendant_path 1 (tree_attach_pendant_path 1 H r) (.inr s)) ≤ simple_walk_hitting_time_index (tree_attach_pendant_path 2 H s) at bad
  rw [hS,hJ] at bad
  norm_num at bad
