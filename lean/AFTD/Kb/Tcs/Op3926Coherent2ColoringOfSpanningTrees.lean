import AFTD.Prelude
import AFTD.Kb.Tcs.GraphHasCoherent2Coloring
import AFTD.Kb.Tcs.GraphPartitionableIntoTwoSpanningTrees

/-!
# op_3926_coherent_2_coloring_of_spanning_trees

Topic: combinatorics   Node: 07a0ff5fb369

Provenance: original. Related work: arXiv:2612.26857, Section 7, Open Question 4

If a simple graph G can be partitioned into two spanning trees, then G admits a coherent 2-coloring with respect to any edge sets X and Y.
-/

/-- Any graph partitionable into two spanning trees admits a coherent 2-coloring for arbitrary edge sets. -/
theorem op_3926_coherent_2_coloring_of_spanning_trees {V : Type*}
    (G : SimpleGraph V) (hG : graph_partitionable_into_two_spanning_trees G)
    (X Y : Set (Sym2 V)) :
    graph_has_coherent_2_coloring G X Y := by
  rcases hG with ⟨T₁, T₂, h_union, h_disj, hT₁, hT₂⟩
  refine ⟨T₁, T₂, h_union, h_disj, ?_, ?_, ?_, ?_⟩
  · exact hT₁.isAcyclic.anti (SimpleGraph.fromEdgeSet_mono Set.sdiff_subset)
  · exact hT₁.isAcyclic.anti (SimpleGraph.fromEdgeSet_mono Set.sdiff_subset)
  · exact hT₂.isAcyclic.anti (SimpleGraph.fromEdgeSet_mono Set.sdiff_subset)
  · exact hT₂.isAcyclic.anti (SimpleGraph.fromEdgeSet_mono Set.sdiff_subset)
