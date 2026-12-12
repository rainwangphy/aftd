import AFTD.Prelude
import AFTD.Kb.Tcs.HasCooperativeColoringTriple

/-!
# cycleGraph_three_has_cooperative_coloring_triple

Topic: combinatorics   Node: 7c640086d4a2

Provenance: formalization of a published result. Source: arXiv:2611.34299, Theorem 1.3

Three copies of the 3-cycle graph C₃ admit a cooperative 3-coloring.
-/

/-- Three copies of the 3-cycle graph C₃ admit a cooperative 3-coloring. -/
theorem cycleGraph_three_has_cooperative_coloring_triple :
    has_cooperative_coloring_triple (SimpleGraph.cycleGraph 3) (SimpleGraph.cycleGraph 3) (SimpleGraph.cycleGraph 3) := by
  refine ⟨{0}, {1}, {2}, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.pairwise_singleton _ _
  · exact Set.pairwise_singleton _ _
  · exact Set.pairwise_singleton _ _
  · simp
  · simp
  · simp
  · ext x
    fin_cases x <;> simp
