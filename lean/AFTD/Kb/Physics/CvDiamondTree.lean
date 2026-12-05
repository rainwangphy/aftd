import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree

/-!
# cv_diamond_tree

Topic: quantum_mechanics   Node: 95682cae66e5

Provenance: formalization of a published result. Source: arXiv:2612.01750

The diamond series-parallel reduction tree cv_diamond_tree, defined as the parallel composition of two paths of length two, each formed by the series composition of two leaves.
-/

/-- The diamond series-parallel motif consisting of two parallel paths of length two. -/
def cv_diamond_tree : SeriesParallelTree :=
  .parallel (.series .leaf .leaf) (.series .leaf .leaf)
