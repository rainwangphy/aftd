import AFTD.Prelude
import AFTD.Kb.Physics.CvDiamondTree
import AFTD.Kb.Physics.CvDiamondMotifUniqueTransition
import AFTD.Kb.Physics.CvEval

/-!
# cv_diamond_tree_fixed_point_exists

Topic: quantum_mechanics   Node: e122bacf326c

Provenance: helper lemma. step towards cv_sp_critical_window_asymmetry

There exists an interior fixed point r in (0,1) of cv_eval cv_diamond_tree.
-/

/-- Existence of an interior fixed point for the continuous-variable diamond motif cv_diamond_tree. -/
theorem cv_diamond_tree_fixed_point_exists :
    ∃ r : ℝ, r ∈ Set.Ioo 0 1 ∧ cv_eval cv_diamond_tree r = r := by
  obtain ⟨r,h0,h1,hfix,_⟩ := cv_diamond_motif_unique_transition
  exact ⟨r,⟨h0,h1⟩,hfix⟩
