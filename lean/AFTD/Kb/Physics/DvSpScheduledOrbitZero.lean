import AFTD.Prelude
import AFTD.Kb.Physics.DvSpScheduledOrbit
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.SpTreeLeafCountPos

/-!
# dv_sp_scheduled_orbit_zero

Topic: quantum_mechanics   Node: 704c4a2df512

Provenance: helper lemma. step towards dv_sp_scheduled_phase_coding

The scheduled orbit at depth zero is the initial input.
-/

/-- The scheduled orbit starts at its input. -/
theorem dv_sp_scheduled_orbit_zero (H : ℕ → SeriesParallelTree) (c : ℝ) : dv_sp_scheduled_orbit H c 0 = c := by first | exact sp_tree_leaf_count_pos | (apply sp_tree_leaf_count_pos <;> assumption) | (apply sp_tree_leaf_count_pos <;> simp_all) | simpa using sp_tree_leaf_count_pos | (simp only [SeriesParallelTree, dv_sp_scheduled_orbit] at *; first | exact sp_tree_leaf_count_pos | (apply sp_tree_leaf_count_pos <;> assumption) | (apply sp_tree_leaf_count_pos <;> simp_all) | simpa using sp_tree_leaf_count_pos)
