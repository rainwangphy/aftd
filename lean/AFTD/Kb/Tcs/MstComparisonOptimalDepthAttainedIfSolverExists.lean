import AFTD.Prelude
import AFTD.Kb.Tcs.MstOptimalComparisonDepth
import AFTD.Kb.Tcs.MstComparisonTreeCorrect
import AFTD.Kb.Tcs.ComparisonDecisionTreeDepth
import AFTD.Kb.Tcs.ComparisonDecisionTree

/-!
# mst_comparison_optimal_depth_attained_if_solver_exists

Topic: algorithms   Node: 02f67a28654b

Provenance: helper lemma. Helper for OP-2680 and the separated-band direct-sum argument: natural-number infima are attained on nonempty sets.

Whenever a finite graph has at least one correct comparison tree, some correct tree attains its optimal comparison depth.
-/

theorem mst_comparison_optimal_depth_attained_if_solver_exists {n m : ℕ}
    (G : SimpleGraph (Fin n)) (edges : Fin m ≃ G.edgeSet)
    (hex : ∃ t : ComparisonDecisionTree m (SimpleGraph (Fin n)), mst_comparison_tree_correct G edges t) :
    ∃ t : ComparisonDecisionTree m (SimpleGraph (Fin n)),
      mst_comparison_tree_correct G edges t ∧ comparison_decision_tree_depth t = mst_optimal_comparison_depth G edges := by
  rcases hex with ⟨t0, ht0⟩
  have hnonempty : {d : ℕ | ∃ t, mst_comparison_tree_correct G edges t ∧ comparison_decision_tree_depth t = d}.Nonempty :=
    ⟨comparison_decision_tree_depth t0, t0, ht0, rfl⟩
  exact Nat.sInf_mem hnonempty
