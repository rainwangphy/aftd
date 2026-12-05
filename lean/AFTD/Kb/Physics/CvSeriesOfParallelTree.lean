import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree

/-!
# cv_series_of_parallel_tree

Topic: quantum_mechanics   Node: 548f25352cef

Provenance: formalization of a published result. Source: arXiv:2612.01750

The nested series-of-parallel reduction tree cv_series_of_parallel_tree, defined as the series composition of two parallel pairs of leaves.
-/

/-- The series-of-parallel reduction tree consisting of two parallel pairs connected in series. -/
def cv_series_of_parallel_tree : SeriesParallelTree :=
  .series (.parallel .leaf .leaf) (.parallel .leaf .leaf)
