import AFTD.Prelude
import AFTD.Kb.Physics.SpTreeHeight
import AFTD.Kb.Physics.CvDiamondTree
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvDiamondMotifUniqueTransition

/-!
# cv_diamond_tree_height

Topic: quantum_mechanics   Node: 7490d3244f35

Provenance: original. Related work: folklore

The diamond series-parallel reduction tree has height exactly two.
-/

/-- The diamond tree has height 2. -/
theorem cv_diamond_tree_height : sp_tree_height cv_diamond_tree = 2 := by first | exact cv_diamond_motif_unique_transition | (apply cv_diamond_motif_unique_transition <;> assumption) | (apply cv_diamond_motif_unique_transition <;> simp_all) | simpa using cv_diamond_motif_unique_transition | (simp only [cv_diamond_tree, sp_tree_height] at *; first | exact cv_diamond_motif_unique_transition | (apply cv_diamond_motif_unique_transition <;> assumption) | (apply cv_diamond_motif_unique_transition <;> simp_all) | simpa using cv_diamond_motif_unique_transition)
