import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree

/-!
# sp_parallel_bundle

Topic: quantum_mechanics   Node: 98c664bd8c2e

Provenance: original. Related work: folklore

The function mapping a natural number j to a series-parallel reduction tree, defined by: 0 and 1 map to leaf, and for any n ≥ 1, sp_parallel_bundle (n + 1) is the left-associated parallel composition of sp_parallel_bundle n with a leaf: (sp_parallel_bundle n).parallel leaf.
-/

/-- The left-associated sequential parallel bundle of j links, mapping 0 and 1 to leaf and n+1 to (sp_parallel_bundle n).parallel leaf. -/
def sp_parallel_bundle : ℕ → SeriesParallelTree := fun j =>
  match j with
  | 0 => SeriesParallelTree.leaf
  | 1 => SeriesParallelTree.leaf
  | n + 1 => (sp_parallel_bundle n).parallel SeriesParallelTree.leaf
