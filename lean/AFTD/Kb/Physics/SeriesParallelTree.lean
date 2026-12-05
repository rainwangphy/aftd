import AFTD.Prelude

/-!
# SeriesParallelTree

Topic: quantum_mechanics   Node: d8f3eea14067

Provenance: formalization of a published result. Source: arXiv:2612.01750

The type of binary series-parallel reduction trees, inductively defined with constructors for an elementary leaf, a series composition of two trees, and a parallel composition of two trees.
-/

/-- The inductive type of binary two-terminal series-parallel reduction trees. -/
inductive SeriesParallelTree where
  | leaf : SeriesParallelTree
  | series : SeriesParallelTree → SeriesParallelTree → SeriesParallelTree
  | parallel : SeriesParallelTree → SeriesParallelTree → SeriesParallelTree
  deriving DecidableEq, Repr
