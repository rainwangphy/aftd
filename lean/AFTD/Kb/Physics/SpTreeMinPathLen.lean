import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree

/-!
# sp_tree_min_path_len

Topic: quantum_mechanics   Node: d0545a2b1ee0

Provenance: formalization of a published result. Source: arXiv:2612.01750

The minimum number of elementary edges on any terminal-to-terminal path in a series-parallel reduction tree, defined recursively to be 1 on leaves, additive on series compositions, and the minimum on parallel compositions.
-/

/-- Minimum elementary edge path length between terminals in a series-parallel reduction tree. -/
def sp_tree_min_path_len : SeriesParallelTree → ℕ
  | .leaf => 1
  | .series t1 t2 => sp_tree_min_path_len t1 + sp_tree_min_path_len t2
  | .parallel t1 t2 => min (sp_tree_min_path_len t1) (sp_tree_min_path_len t2)
