import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree

/-!
# sp_tree_leaf_count

Topic: quantum_mechanics   Node: b1d4e6058fbd

Provenance: original. Related work: folklore

The number of elementary leaves in a series-parallel reduction tree, defined to be 1 at a leaf and the sum of child leaf counts at series and parallel nodes.
-/

/-- The number of elementary leaves in a series-parallel reduction tree. -/
def sp_tree_leaf_count : SeriesParallelTree → ℕ := fun H =>
  match H with
  | SeriesParallelTree.leaf => 1
  | SeriesParallelTree.series t1 t2 => sp_tree_leaf_count t1 + sp_tree_leaf_count t2
  | SeriesParallelTree.parallel t1 t2 => sp_tree_leaf_count t1 + sp_tree_leaf_count t2
