import AFTD.Prelude
import AFTD.Kb.Tcs.GraphHasCoherent2Coloring
import AFTD.Kb.Tcs.GraphPartitionableIntoTwoSpanningTrees

/-!
# op_3926_coherent_2_coloring_le_four

Topic: combinatorics   Node: 7fae5893446b

Provenance: original. Related work: arXiv:2612.26857, Section 7, Open Question 4

Let G be a finite simple graph on at most four vertices and let s and t be distinct vertices of G. If both G - s and G - t can each be partitioned into two spanning trees, then G admits a coherent 2-coloring with respect to the incidence sets of s and t.
-/

open Classical in
private lemma op_3926_not_two_spanning_trees_of_card_le_three {W : Type*} [Fintype W] [DecidableEq W]
    (hcard : Fintype.card W ≤ 3) (hcard2 : 2 ≤ Fintype.card W)
    (G : SimpleGraph W) : ¬ graph_partitionable_into_two_spanning_trees G := by
  rintro ⟨T₁, T₂, hT_union, hT_disj, hT₁, hT₂⟩
  have hT1_sub : T₁ ⊆ G.edgeSet := by rw [← hT_union]; exact Set.subset_union_left
  have hT2_sub : T₂ ⊆ G.edgeSet := by rw [← hT_union]; exact Set.subset_union_right
  have hT1_set : (SimpleGraph.fromEdgeSet T₁).edgeSet = T₁ := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    have hsub : T₁ ⊆ Sym2.diagSetᶜ := hT1_sub.trans G.edgeSet_subset_compl_diagSet
    ext e; simp only [Set.mem_sdiff]; constructor
    · rintro ⟨he, -⟩; exact he
    · intro he; exact ⟨he, hsub he⟩
  have hT2_set : (SimpleGraph.fromEdgeSet T₂).edgeSet = T₂ := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    have hsub : T₂ ⊆ Sym2.diagSetᶜ := hT2_sub.trans G.edgeSet_subset_compl_diagSet
    ext e; simp only [Set.mem_sdiff]; constructor
    · rintro ⟨he, -⟩; exact he
    · intro he; exact ⟨he, hsub he⟩
  have hT1_finset : (SimpleGraph.fromEdgeSet T₁).edgeFinset = T₁.toFinset := by
    ext e; simp [SimpleGraph.mem_edgeFinset, hT1_set]
  have hT2_finset : (SimpleGraph.fromEdgeSet T₂).edgeFinset = T₂.toFinset := by
    ext e; simp [SimpleGraph.mem_edgeFinset, hT2_set]
  have h1 := SimpleGraph.IsTree.card_edgeFinset (G := SimpleGraph.fromEdgeSet T₁) hT₁
  have h2 := SimpleGraph.IsTree.card_edgeFinset (G := SimpleGraph.fromEdgeSet T₂) hT₂
  rw [hT1_finset] at h1
  rw [hT2_finset] at h2
  have h_disj_fin : Disjoint T₁.toFinset T₂.toFinset := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    simp only [Set.mem_toFinset] at ha hb
    rintro rfl
    exact Set.disjoint_left.mp hT_disj ha hb
  have h_union_fin : (T₁ ∪ T₂).toFinset = T₁.toFinset ∪ T₂.toFinset := Set.toFinset_union T₁ T₂
  have h_G_card : G.edgeFinset.card = T₁.toFinset.card + T₂.toFinset.card := by
    have h_edgeFinset : G.edgeFinset = (T₁ ∪ T₂).toFinset := by
      ext e; simp [SimpleGraph.mem_edgeFinset, ← hT_union]
    rw [h_edgeFinset, h_union_fin, Finset.card_union_of_disjoint h_disj_fin]
  have h_G_le : G.edgeFinset.card ≤ (Fintype.card W).choose 2 := by
    rw [← SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    exact Finset.card_le_card (SimpleGraph.edgeFinset_subset_edgeFinset.mpr le_top)
  have hc1 : T₁.toFinset.card = Fintype.card W - 1 := by omega
  have hc2 : T₂.toFinset.card = Fintype.card W - 1 := by omega
  rw [hc1, hc2] at h_G_card
  have h_ineq : 2 * (Fintype.card W - 1) ≤ (Fintype.card W).choose 2 := by omega
  generalize Fintype.card W = k at hcard hcard2 h_ineq
  interval_cases k <;> revert h_ineq <;> decide

/-- For graphs on at most 4 vertices, vertex-deleted two-spanning-tree partitions imply a coherent 2-coloring. -/
theorem op_3926_coherent_2_coloring_le_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s t : V) (hst : s ≠ t)
    (hcard : Fintype.card V ≤ 4)
    (hs : graph_partitionable_into_two_spanning_trees (G.induce ({s}ᶜ : Set V)))
    (ht : graph_partitionable_into_two_spanning_trees (G.induce ({t}ᶜ : Set V))) :
    graph_has_coherent_2_coloring G (G.incidenceSet s) (G.incidenceSet t) := by
  classical
  by_cases hc : Fintype.card V ≤ 2
  · use G.edgeSet, ∅
    refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
    all_goals
      apply SimpleGraph.IsAcyclic.of_card_le_two
      simp [hc]
  · have hW_card : Fintype.card ({s}ᶜ : Set V) = Fintype.card V - 1 := by
      have := Fintype.card_compl_set ({s} : Set V)
      rw [this]
      simp
    have hW_le3 : Fintype.card ({s}ᶜ : Set V) ≤ 3 := by omega
    have hW_ge2 : 2 ≤ Fintype.card ({s}ᶜ : Set V) := by omega
    exfalso
    exact op_3926_not_two_spanning_trees_of_card_le_three hW_le3 hW_ge2 (G.induce ({s}ᶜ : Set V)) hs
