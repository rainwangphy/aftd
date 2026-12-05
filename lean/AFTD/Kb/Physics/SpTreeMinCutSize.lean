import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree

/-!
# sp_tree_min_cut_size

Topic: quantum_mechanics   Node: 4a7ae386b016

Provenance: formalization of a published result. Source: arXiv:2612.01750

The minimum terminal cut size of a series-parallel reduction tree, defined recursively to be 1 on leaves, the minimum on series compositions, and additive on parallel compositions.
-/

/-- Minimum terminal cut size of a series-parallel reduction tree. -/
def sp_tree_min_cut_size : SeriesParallelTree → ℕ
  | .leaf => 1
  | .series t1 t2 => min (sp_tree_min_cut_size t1) (sp_tree_min_cut_size t2)
  | .parallel t1 t2 => sp_tree_min_cut_size t1 + sp_tree_min_cut_size t2
