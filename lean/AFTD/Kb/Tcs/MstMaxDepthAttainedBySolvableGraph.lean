import AFTD.Prelude
import AFTD.Kb.Tcs.MstMaxDepthAttained
import AFTD.Kb.Tcs.MstComparisonDepthZeroOnTrees
import AFTD.Kb.Tcs.MstComparisonTreeCorrect
import AFTD.Kb.Tcs.MstOptimalComparisonDepth
import AFTD.Kb.Tcs.ComparisonDecisionTree
import AFTD.Kb.Tcs.ComparisonDecisionTreeDepth
import AFTD.Kb.Tcs.MstWeight
import AFTD.Kb.Tcs.MstMaxComparisonDepth
import AFTD.Kb.Tcs.ComparisonDecisionTreeEval

/-!
# mst_max_depth_attained_by_solvable_graph

Topic: algorithms   Node: 3ef3a14466b8

Provenance: helper lemma. Helper for OP-2680, https://arxiv.org/abs/2611.40522.

For every positive edge count, the maximum minimum-spanning-tree comparison depth is attained by a connected simple graph for which a correct comparison tree exists.
-/

theorem mst_max_depth_attained_by_solvable_graph (m : ℕ) (hm : 0 < m) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (edges : Fin m ≃ G.edgeSet),
      G.Connected ∧ mst_optimal_comparison_depth G edges = mst_max_comparison_depth m ∧
      ∃ t : ComparisonDecisionTree m (SimpleGraph (Fin n)), mst_comparison_tree_correct G edges t := by
  classical
  have leaf_correct {n k : ℕ} (GG : SimpleGraph (Fin n)) (EE : Fin k ≃ GG.edgeSet)
      (hGG : GG.IsTree) : mst_comparison_tree_correct GG EE (.leaf GG) := by
    intro w hw
    change GG ≤ GG ∧ GG.IsTree ∧ (∑ e ∈ GG.edgeFinset, w e) = mst_weight GG w
    refine ⟨le_rfl, hGG, ?_⟩
    unfold mst_weight
    have equal : {z : ℝ | ∃ T : SimpleGraph (Fin n), ∃ _ : T ≤ GG, ∃ _ : T.IsTree,
        (∑ e ∈ T.edgeFinset, w e) = z} = {∑ e ∈ GG.edgeFinset, w e} := by
      ext z
      constructor
      · rintro ⟨T, hle, ht, rfl⟩
        have hrev := (SimpleGraph.isTree_iff_minimal_connected.mp hGG).2 ht.connected hle
        rw [le_antisymm hle hrev]
        rfl
      · rintro rfl
        exact ⟨GG, le_rfl, hGG, rfl⟩
    rw [equal, csInf_singleton]
  by_cases hz : mst_max_comparison_depth m = 0
  · let root : Fin (m+1) := ⟨0, by omega⟩
    let G := SimpleGraph.starGraph root
    have tree : G.IsTree := SimpleGraph.isTree_starGraph root
    have h := tree.card_edgeFinset
    simp only [Fintype.card_fin] at h
    have edgecard : Fintype.card G.edgeSet = m := by
      rw [← SimpleGraph.edgeFinset_card]
      omega
    let edges : Fin m ≃ G.edgeSet := Fintype.equivOfCardEq (by simpa [edgecard])
    refine ⟨m+1,G,edges,tree.connected,?_,.leaf G,?_⟩
    · rw [mst_comparison_depth_zero_on_trees G edges tree, hz]
    · exact leaf_correct G edges tree
  · obtain ⟨n,G,edges,hc,hmax⟩ := mst_max_depth_attained m hm
    refine ⟨n,G,edges,hc,hmax,?_⟩
    by_contra hn
    have hempty : {d : ℕ | ∃ t : ComparisonDecisionTree m (SimpleGraph (Fin n)),
        mst_comparison_tree_correct G edges t ∧ comparison_decision_tree_depth t = d} = ∅ := by
      ext d
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨t, ht, _⟩
      exact hn ⟨t,ht⟩
    have hzero : mst_optimal_comparison_depth G edges = 0 := by
      unfold mst_optimal_comparison_depth
      rw [hempty]
      exact Nat.sInf_empty
    exact hz (hmax.symm.trans hzero)
