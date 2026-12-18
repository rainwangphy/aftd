import AFTD.Prelude
import AFTD.Kb.Physics.CvSpMotifSet
import AFTD.Kb.Physics.SpTreeLeafCount
import AFTD.Kb.Physics.SeriesParallelTree

/-!
# cv_sp_leaf_counts

Topic: quantum_mechanics   Node: 45becfee9741

Provenance: formalization of a published result. Source: arXiv:2612.01750

The set of leaf counts of binary series-parallel motifs of height at most h with shortest path and minimum cut at least two whose homogeneous output at input t is at least t.
-/

/-- Leaf counts of admissible series-parallel motifs for CV repeaters. -/
def cv_sp_leaf_counts (t : ℝ) (h : ℕ) : Set ℕ := sp_tree_leaf_count '' cv_sp_motif_set t h
