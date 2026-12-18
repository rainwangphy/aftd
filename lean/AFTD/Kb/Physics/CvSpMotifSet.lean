import AFTD.Prelude
import AFTD.Kb.Physics.SpTreeHeight
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.SpTreeMinCutSize
import AFTD.Kb.Physics.SeriesParallelTree

/-!
# cv_sp_motif_set

Topic: quantum_mechanics   Node: 5c0e540b6cd7

Provenance: formalization of a published result. Source: arXiv:2612.01750

The set of binary series-parallel motifs of height at most h with shortest terminal path and minimum terminal cut both at least two whose homogeneous output at input t is at least t.
-/

/-- Set of binary series-parallel motifs of height at most h with min path and cut at least 2 and output at least t. -/
def cv_sp_motif_set (t : ℝ) (h : ℕ) : Set SeriesParallelTree := {H | sp_tree_height H ≤ h ∧ 2 ≤ sp_tree_min_path_len H ∧ 2 ≤ sp_tree_min_cut_size H ∧ t ≤ cv_eval H t}
