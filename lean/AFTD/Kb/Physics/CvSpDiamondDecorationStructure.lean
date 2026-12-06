import AFTD.Prelude
import AFTD.Kb.Physics.CvSpDiamondDecorationTree
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvDiamondTree
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.SpTreeMinCutSize
import AFTD.Kb.Physics.CvParallel
import AFTD.Kb.Physics.SeriesParallelTree

/-!
# cv_sp_diamond_decoration_structure

Topic: quantum_mechanics   Node: b2c7e2cd0f7b

Provenance: helper lemma. Explicit same-threshold construction for OP-3076

Every recursively decorated diamond has shortest path two, minimum cut two plus its decoration depth, and the same interior fixed points as the original diamond.
-/

theorem cv_sp_diamond_decoration_structure (r : ℝ) (hfix : cv_eval cv_diamond_tree r = r) :
    ∀ n : ℕ, sp_tree_min_path_len (cv_sp_diamond_decoration_tree n) = 2 ∧
      sp_tree_min_cut_size (cv_sp_diamond_decoration_tree n) = n+2 ∧
      cv_eval (cv_sp_diamond_decoration_tree n) r = r := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp [cv_sp_diamond_decoration_tree, cv_diamond_tree, sp_tree_min_path_len]
    · simp [cv_sp_diamond_decoration_tree, cv_diamond_tree, sp_tree_min_cut_size]
    · simpa [cv_sp_diamond_decoration_tree] using hfix
  | succ n ih =>
    obtain ⟨hp, hc, he⟩ := ih
    have hstep : cv_sp_diamond_decoration_tree (n+1) =
        (SeriesParallelTree.leaf.series SeriesParallelTree.leaf).parallel
          ((cv_sp_diamond_decoration_tree n).series (cv_sp_diamond_decoration_tree n)) := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep]
      simp [sp_tree_min_path_len, hp]
    · rw [hstep]
      simp [sp_tree_min_cut_size, hc]
      omega
    · rw [hstep]
      simp only [cv_eval, he]
      simpa [cv_diamond_tree, cv_eval] using hfix
