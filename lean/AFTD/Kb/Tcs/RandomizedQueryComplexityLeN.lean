import AFTD.Prelude
import AFTD.Kb.Tcs.RandomizedQueryComplexityLeDtDepth
import AFTD.Kb.Tcs.DecisionTree
import AFTD.Kb.Tcs.RandomizedQueryComplexity
import AFTD.Kb.Tcs.DecisionTreeBuildFullDepth
import AFTD.Kb.Tcs.DecisionTreeDepth
import AFTD.Kb.Tcs.DecisionTreeBuildFullEval
import AFTD.Kb.Tcs.DecisionTreeEval
import AFTD.Kb.Tcs.DecisionTreeBuildFull
import AFTD.Kb.Tcs.DtDepth

/-!
# randomized_query_complexity_le_n

Topic: complexity_basics   Node: 1d5dcf1d3dee

Provenance: formalization of a published result. Source: arXiv:2612.04325, Sec. 1

For every Boolean function f on n variables, the randomized query complexity of f is at most n.
-/

/-- Randomized query complexity of a Boolean function on n variables is at most n. -/
theorem randomized_query_complexity_le_n {n : ℕ} (f : (Fin n → Bool) → Bool) :
    randomized_query_complexity f ≤ n := by
  have hdt : dtDepth f ≤ n := by
    classical
    dsimp [dtDepth]
    apply Nat.find_le
    refine ⟨DecisionTree.buildFull f 0 (fun _ => false), ?_, ?_⟩
    · exact DecisionTree.buildFull_depth f 0 (Nat.zero_le n) _
    · intro x
      exact DecisionTree.buildFull_eval f 0 (Nat.zero_le n) _ x (fun _ hi => by omega)
  exact (randomized_query_complexity_le_dtDepth f).trans hdt
