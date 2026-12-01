import AFTD.Prelude
import AFTD.Kb.Tcs.MstOptimalComparisonDepth
import AFTD.Kb.Tcs.MstComparisonTreeCorrect
import AFTD.Kb.Tcs.ComparisonDecisionTree
import AFTD.Kb.Tcs.ComparisonDecisionTreeEval
import AFTD.Kb.Tcs.ComparisonDecisionTreeDepth
import AFTD.Kb.Tcs.MstWeight

/-!
# mst_comparison_depth_zero_on_trees

Topic: algorithms   Node: e128d1669bd4

Provenance: helper lemma. arXiv:2611.40522, Section 1 (Model and Results), Corollary 4 and Theorem 5. OP-2680.

A connected graph which is itself a tree requires zero comparisons under any edge labelling. Returning the graph is always correct.
-/

theorem mst_comparison_depth_zero_on_trees {n m : ℕ} (G : SimpleGraph (Fin n))
    (edges : Fin m ≃ G.edgeSet) (hG : G.IsTree) : mst_optimal_comparison_depth G edges = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  refine ⟨ComparisonDecisionTree.leaf G, ?_, rfl⟩
  intro w hw
  change G ≤ G ∧ G.IsTree ∧ (∑ e ∈ G.edgeFinset, w e) = mst_weight G w
  refine ⟨le_rfl, hG, ?_⟩
  unfold mst_weight
  have equal : {z : ℝ | ∃ T : SimpleGraph (Fin n), ∃ _ : T ≤ G, ∃ _ : T.IsTree,
          (∑ e ∈ T.edgeFinset, w e) = z} = {∑ e ∈ G.edgeFinset, w e} := by
    ext z
    constructor
    · rintro ⟨T, hle, ht, rfl⟩
      have hrev := (SimpleGraph.isTree_iff_minimal_connected.mp hG).2 ht.connected hle
      rw [le_antisymm hle hrev]
      rfl
    · rintro rfl
      exact ⟨G, le_rfl, hG, rfl⟩
  rw [equal, csInf_singleton]
