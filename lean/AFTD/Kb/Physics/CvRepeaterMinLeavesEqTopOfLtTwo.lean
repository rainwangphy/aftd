import AFTD.Prelude
import AFTD.Kb.Physics.CvRepeaterMinLeaves
import AFTD.Kb.Physics.SpTreeHeightGeTwo
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.CvSpMotifSet
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.SpTreeMinCutSize
import AFTD.Kb.Physics.SpTreeHeight
import AFTD.Kb.Physics.SpTreeLeafCount
import AFTD.Kb.Physics.CvSpLeafCounts

/-!
# cv_repeater_min_leaves_eq_top_of_lt_two

Topic: quantum_mechanics   Node: dc1e57425539

Provenance: original. Related work: folklore

For any input t and round budget h < 2, the minimum leaf count M(t,h) is infinite because no binary series-parallel motif has both shortest path and minimum cut at least two with height strictly less than two.
-/

/-- M(t,h) = top for all h < 2 due to the structural height lower bound. -/
theorem cv_repeater_min_leaves_eq_top_of_lt_two (t : ℝ) (h : ℕ) (hh : h < 2) :
    cv_repeater_min_leaves t h = ⊤ := by
  have hempty : cv_sp_motif_set t h = ∅ := by
    ext H
    simp only [cv_sp_motif_set, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hle, hpath, hcut, -⟩
    have := sp_tree_height_ge_two H hpath hcut
    omega
  have hleaf : cv_sp_leaf_counts t h = ∅ := by
    simp [cv_sp_leaf_counts, hempty]
  simp [cv_repeater_min_leaves, hleaf]
