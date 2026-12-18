import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree

/-!
# sp_tree_height

Topic: quantum_mechanics   Node: 0f0243a96de2

Provenance: original. Related work: folklore

The height of a binary series-parallel reduction tree, with elementary leaves having height zero, and series or parallel compositions having height one plus the maximum child height.
-/

/-- Height of a binary series-parallel reduction tree with leaf height zero. -/
def sp_tree_height : SeriesParallelTree → ℕ
  | .leaf => 0
  | .series A B => max (sp_tree_height A) (sp_tree_height B) + 1
  | .parallel A B => max (sp_tree_height A) (sp_tree_height B) + 1
