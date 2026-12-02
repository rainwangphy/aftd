import AFTD.Prelude
import AFTD.Kb.Tcs.MstMaxDepthAttainedBySolvableGraph
import AFTD.Kb.Tcs.MstJoinedCorrectTreeDepthLower
import AFTD.Kb.Tcs.MstMaxComparisonDepth
import AFTD.Kb.Tcs.JoinedGraphConnected
import AFTD.Kb.Tcs.JoinedGraphLabels
import AFTD.Kb.Tcs.FiniteRootGluingEmbeddings
import AFTD.Kb.Tcs.ComparisonDecisionTreeDepth
import AFTD.Kb.Tcs.MstComparisonTreeCorrect
import AFTD.Kb.Tcs.MstOptimalComparisonDepth
import AFTD.Kb.Tcs.ComparisonDecisionTree

/-!
# mst_max_depth_superadditive_if_joined_solvers

Topic: algorithms   Node: 4ad4342ec492

Provenance: helper lemma. Helper for OP-2680, https://arxiv.org/abs/2611.40522.

The maximum minimum-spanning-tree comparison depth is superadditive if correct comparison trees on two connected labelled graphs can be combined on any compatible one-vertex gluing.
-/

theorem mst_max_depth_superadditive_if_joined_solvers
    (hjoin : ∀ {n1 n2 N a b : ℕ}
      (G1 : SimpleGraph (Fin n1)) (G2 : SimpleGraph (Fin n2))
      (labels1 : Fin a ≃ G1.edgeSet) (labels2 : Fin b ≃ G2.edgeSet)
      (f : Fin n1 ↪ Fin N) (g : Fin n2 ↪ Fin N) (r : Fin N)
      (root1 : Fin n1) (root2 : Fin n2), f root1 = r → g root2 = r →
      (∀ x y, f x = g y → f x = r) →
      (∀ z, (∃ x, f x = z) ∨ (∃ y, g y = z)) →
      G1.Connected → G2.Connected →
      ∀ (labels : Fin (a+b) ≃ (G1.map f ⊔ G2.map g).edgeSet),
      (∀ i, (labels (Fin.castAdd b i)).val = (labels1 i).val.map f) →
      (∀ j, (labels (Fin.natAdd a j)).val = (labels2 j).val.map g) →
      (∃ t : ComparisonDecisionTree a (SimpleGraph (Fin n1)), mst_comparison_tree_correct G1 labels1 t) →
      (∃ t : ComparisonDecisionTree b (SimpleGraph (Fin n2)), mst_comparison_tree_correct G2 labels2 t) →
      ∃ t : ComparisonDecisionTree (a+b) (SimpleGraph (Fin N)),
        mst_comparison_tree_correct (G1.map f ⊔ G2.map g) labels t) :
    ∀ a b, mst_max_comparison_depth a + mst_max_comparison_depth b ≤ mst_max_comparison_depth (a+b) := by
  classical
  intro a b
  have hz : mst_max_comparison_depth 0 = 0 := by simp [mst_max_comparison_depth]
  by_cases ha : a = 0
  · subst a; simpa only [hz,Nat.zero_add] using (le_refl (mst_max_comparison_depth b))
  by_cases hb : b = 0
  · subst b; simpa only [hz,Nat.add_zero] using (le_refl (mst_max_comparison_depth a))
  have ha' : 0 < a := Nat.pos_of_ne_zero ha
  have hb' : 0 < b := Nat.pos_of_ne_zero hb
  obtain ⟨n1,G1,E1,hc1,hmax1,t1,ht1⟩ := mst_max_depth_attained_by_solvable_graph a ha'
  obtain ⟨n2,G2,E2,hc2,hmax2,t2,ht2⟩ := mst_max_depth_attained_by_solvable_graph b hb'
  have hn1 : 0 < n1 := Fin.pos_iff_nonempty.mpr hc1.nonempty
  have hn2 : 0 < n2 := Fin.pos_iff_nonempty.mpr hc2.nonempty
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn1)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn2)
  obtain ⟨f,g,hroot,hcover,hinter⟩ := finite_root_gluing_embeddings n k
  let r := f 0
  have hr1 : f 0 = r := rfl
  have hr2 : g 0 = r := hroot.symm
  have overlap : ∀ x y, f x = g y → f x = r := by
    intro x y h
    obtain ⟨hx,hy⟩ := hinter x y h
    subst x
    rfl
  let H := G1.map f ⊔ G2.map g
  have hc : H.Connected := joined_graph_connected G1 G2 f g 0 0 hroot hcover hc1 hc2
  obtain ⟨E,lab1,lab2⟩ := joined_graph_labels G1 G2 f g r overlap E1 E2
  obtain ⟨q,hq⟩ := hjoin G1 G2 E1 E2 f g r 0 0 hr1 hr2 overlap hcover hc1 hc2 E lab1 lab2 ⟨t1,ht1⟩ ⟨t2,ht2⟩
  have hs : {d : ℕ | ∃ t : ComparisonDecisionTree (a+b) (SimpleGraph (Fin ((n+1)+k))),
      mst_comparison_tree_correct H E t ∧ comparison_decision_tree_depth t = d}.Nonempty :=
    ⟨_,q,hq,rfl⟩
  obtain ⟨t,ht,hdepth⟩ := Nat.sInf_mem hs
  have lower := mst_joined_correct_tree_depth_lower G1 G2 E1 E2 f g r 0 0 hr1 hr2
    overlap hcover hc1 hc2 E lab1 lab2 t ht
  have hupper : mst_optimal_comparison_depth H E ≤ mst_max_comparison_depth (a+b) := by
    unfold mst_max_comparison_depth
    rw [if_neg (by omega : a+b ≠ 0)]
    have bounded : BddAbove {d : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n))
        (edges : Fin (a+b) ≃ G.edgeSet), G.Connected ∧ mst_optimal_comparison_depth G edges = d} := by
      let P := Σ n : Fin (a+b+2), Σ G : SimpleGraph (Fin n.val), Fin (a+b) ≃ G.edgeSet
      let value : P → ℕ := fun p => mst_optimal_comparison_depth p.2.1 p.2.2
      have hr : (Set.range value).Finite := Set.finite_range value
      apply hr.bddAbove.mono
      rintro d ⟨nn,GG,edges,connected,rfl⟩
      have h := connected.card_vert_le_card_edgeSet_add_one
      have edgecard : Nat.card GG.edgeSet = a+b := by
        rw [Nat.card_eq_fintype_card]
        simpa using (Fintype.card_congr edges).symm
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, edgecard] at h
      let idx : Fin (a+b+2) := ⟨nn, by omega⟩
      exact ⟨⟨idx,GG,edges⟩,rfl⟩
    apply le_csSup bounded
    exact ⟨_,H,E,hc,rfl⟩
  change comparison_decision_tree_depth t = mst_optimal_comparison_depth H E at hdepth
  rw [hmax1,hmax2,hdepth] at lower
  exact lower.trans hupper
