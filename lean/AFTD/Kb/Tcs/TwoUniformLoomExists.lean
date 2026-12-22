import AFTD.Prelude
import AFTD.Kb.Tcs.IsLoom
import AFTD.Kb.Tcs.HypergraphMatchingNumber

/-!
# two_uniform_loom_exists

Topic: combinatorics   Node: f1c6daa04b22

Provenance: helper lemma. folklore

There exists a (2, 2)-loom (A, B) on Fin 4 where both components admit a perfect matching, satisfying ν(A) = 2 and ν(B) = 2.
-/

/-- There exists a (2,2)-loom on Fin 4 where both components admit a perfect matching of size 2. -/
theorem two_uniform_loom_exists :
    ∃ (A B : Finset (Finset (Fin 4))),
      is_loom 2 2 A B ∧
      hypergraph_matching_number A = 2 ∧
      hypergraph_matching_number B = 2 := by
  refine ⟨{ {0, 1}, {2, 3} }, { {0, 2}, {0, 3}, {1, 2}, {1, 3} }, ?_, ?_, ?_⟩
  · unfold is_loom
    decide
  · unfold hypergraph_matching_number
    decide
  · unfold hypergraph_matching_number
    decide
