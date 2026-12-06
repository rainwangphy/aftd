import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree

/-!
# sp_path

Topic: quantum_mechanics   Node: 70310cae7ec9

Provenance: original. Related work: folklore

The function mapping a natural number j to a series-parallel reduction tree, defined by: 0 and 1 map to leaf, and for any n ≥ 1, sp_path (n + 1) is the left-associated series composition of sp_path n with a leaf: (sp_path n).series leaf.
-/

/-- The left-associated path of j links in series, mapping 0 and 1 to leaf and n+1 to (sp_path n).series leaf. -/
def sp_path : ℕ → SeriesParallelTree := fun j =>
  match j with
  | 0 => SeriesParallelTree.leaf
  | 1 => SeriesParallelTree.leaf
  | n + 1 => (sp_path n).series SeriesParallelTree.leaf
