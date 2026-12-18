import AFTD.Prelude
import AFTD.Kb.Tcs.GraphPartitionableIntoTwoSpanningTrees

/-!
# op_3926_degree_eq_of_two_spanning_trees

Topic: combinatorics   Node: 4172a2189f66

Provenance: original. Related work: arXiv:2612.26857, Section 7, Open Question 4

Let G be a finite simple graph and let s and t be distinct vertices of G. If both G - s and G - t can each be partitioned into two spanning trees, then the degree of s equals the degree of t in G.
-/

lemma op_3926_degree_eq_of_two_spanning_trees_partition_card
    {W : Type*} [Fintype W] (H : SimpleGraph W) [Fintype H.edgeSet]
    (hH : graph_partitionable_into_two_spanning_trees H) :
    H.edgeFinset.card + 2 = 2 * Fintype.card W := by
  classical
  unfold graph_partitionable_into_two_spanning_trees at hH
  rcases hH with ⟨T₁, T₂, hunion, hdisj, htree₁, htree₂⟩
  have hT₁_edge : (SimpleGraph.fromEdgeSet T₁).edgeSet = T₁ := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
    exact Set.disjoint_left.mpr fun e heT heDiag => by
      have heH : e ∈ H.edgeSet := by
        rw [← hunion]
        exact Set.mem_union_left T₂ heT
      exact H.not_isDiag_of_mem_edgeSet heH heDiag
  have hT₂_edge : (SimpleGraph.fromEdgeSet T₂).edgeSet = T₂ := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
    exact Set.disjoint_left.mpr fun e heT heDiag => by
      have heH : e ∈ H.edgeSet := by
        rw [← hunion]
        exact Set.mem_union_right T₁ heT
      exact H.not_isDiag_of_mem_edgeSet heH heDiag
  have hFunion :
      (SimpleGraph.fromEdgeSet T₁).edgeFinset ∪
        (SimpleGraph.fromEdgeSet T₂).edgeFinset = H.edgeFinset := by
    ext e
    simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, hT₁_edge, hT₂_edge]
    rw [← hunion]
    simp
  have hFdisj : Disjoint (SimpleGraph.fromEdgeSet T₁).edgeFinset
      (SimpleGraph.fromEdgeSet T₂).edgeFinset := by
    rw [← Finset.disjoint_coe]
    simp only [SimpleGraph.coe_edgeFinset, hT₁_edge, hT₂_edge]
    exact hdisj
  have hcardH :
      H.edgeFinset.card =
        (SimpleGraph.fromEdgeSet T₁).edgeFinset.card +
          (SimpleGraph.fromEdgeSet T₂).edgeFinset.card := by
    rw [← hFunion]
    exact Finset.card_union_eq_card_add_card.mpr hFdisj
  have hcard₁ := htree₁.card_edgeFinset
  have hcard₂ := htree₂.card_edgeFinset
  omega

/-- If G - s and G - t each partition into two spanning trees, s and t have equal degree in G. -/
theorem op_3926_degree_eq_of_two_spanning_trees {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V) (hst : s ≠ t)
    (hs : graph_partitionable_into_two_spanning_trees (G.induce ({s}ᶜ : Set V)))
    (ht : graph_partitionable_into_two_spanning_trees (G.induce ({t}ᶜ : Set V))) :
    G.degree s = G.degree t := by
  classical
  have hcardSubS :
      Fintype.card {x : V // x ∈ ({s}ᶜ : Set V)} = Fintype.card V - 1 := by
    have h := Fintype.card_subtype_compl (fun x : V => x = s)
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff, Fintype.card_subtype_eq] using h
  have hcardSubT :
      Fintype.card {x : V // x ∈ ({t}ᶜ : Set V)} = Fintype.card V - 1 := by
    have h := Fintype.card_subtype_compl (fun x : V => x = t)
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff, Fintype.card_subtype_eq] using h
  have hs_card := op_3926_degree_eq_of_two_spanning_trees_partition_card
    (G.induce ({s}ᶜ : Set V)) hs
  have ht_card := op_3926_degree_eq_of_two_spanning_trees_partition_card
    (G.induce ({t}ᶜ : Set V)) ht
  rw [hcardSubS] at hs_card
  rw [hcardSubT] at ht_card
  have hEdgesEq :
      (G.induce ({s}ᶜ : Set V)).edgeFinset.card =
        (G.induce ({t}ᶜ : Set V)).edgeFinset.card := by
    omega
  have hsubS :
      (G.induce ({s}ᶜ : Set V)).edgeFinset.card =
        G.edgeFinset.card - G.degree s := by
    rw [SimpleGraph.card_edgeFinset_induce_compl_singleton,
      SimpleGraph.card_edgeFinset_deleteIncidenceSet]
  have hsubT :
      (G.induce ({t}ᶜ : Set V)).edgeFinset.card =
        G.edgeFinset.card - G.degree t := by
    rw [SimpleGraph.card_edgeFinset_induce_compl_singleton,
      SimpleGraph.card_edgeFinset_deleteIncidenceSet]
  have hsubEq : G.edgeFinset.card - G.degree s = G.edgeFinset.card - G.degree t := by
    rw [← hsubS, ← hsubT]
    exact hEdgesEq
  have hds : G.degree s ≤ G.edgeFinset.card := G.degree_le_card_edgeFinset s
  have hdt : G.degree t ≤ G.edgeFinset.card := G.degree_le_card_edgeFinset t
  omega
