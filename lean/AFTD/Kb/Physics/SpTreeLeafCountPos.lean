import AFTD.Prelude
import AFTD.Kb.Physics.SpTreeLeafCount
import AFTD.Kb.Physics.SeriesParallelTree

/-!
# sp_tree_leaf_count_pos

Topic: quantum_mechanics   Node: ba233033d7b6

Provenance: helper lemma. folklore

Every series-parallel reduction tree has at least one elementary leaf.
-/

/-- Every series-parallel reduction tree has at least one elementary leaf. -/
theorem sp_tree_leaf_count_pos (H : SeriesParallelTree) : 1 ≤ sp_tree_leaf_count H := by
  induction H with
  | leaf => simp [sp_tree_leaf_count]
  | series t1 t2 ih1 ih2 =>
    simp [sp_tree_leaf_count]
    omega
  | parallel t1 t2 ih1 ih2 =>
    simp [sp_tree_leaf_count]
    omega
