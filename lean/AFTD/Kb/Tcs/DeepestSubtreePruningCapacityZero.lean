import AFTD.Prelude
import AFTD.Kb.Tcs.DeepestSubtreePruningCapacity

/-!
# deepest_subtree_pruning_capacity_zero

Topic: graphs   Node: 260d7d824a85

Provenance: helper lemma. arXiv:2612.24508 Lemma 4.1

For any natural number W, the deepest-subtree pruning capacity deepest_subtree_pruning_capacity 0 W is equal to 0.
-/

/-- For any W, the deepest-subtree pruning capacity at k = 0 is 0. -/
theorem deepest_subtree_pruning_capacity_zero (W : ℕ) : deepest_subtree_pruning_capacity 0 W = 0 := by
  simp [deepest_subtree_pruning_capacity]
