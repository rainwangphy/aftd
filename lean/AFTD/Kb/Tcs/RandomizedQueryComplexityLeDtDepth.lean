import AFTD.Prelude
import AFTD.Kb.Tcs.DecisionTree
import AFTD.Kb.Tcs.RandomizedQueryComplexity
import AFTD.Kb.Tcs.DecisionTreeDepth
import AFTD.Kb.Tcs.DecisionTreeEval
import AFTD.Kb.Tcs.DtDepth
import AFTD.Kb.Tcs.DecisionTreeExistsDtreeOfDtDepth

/-!
# randomized_query_complexity_le_dtDepth

Topic: complexity_basics   Node: a5d14370561a

Provenance: formalization of a published result. Source: arXiv:2612.04325, Sec. 1

For every Boolean function f on n variables, the randomized query complexity of f is at most its deterministic decision-tree depth dtDepth f.
-/

/-- Randomized query complexity is bounded by deterministic decision tree depth. -/
theorem randomized_query_complexity_le_dtDepth {n : ℕ} (f : (Fin n → Bool) → Bool) :
    randomized_query_complexity f ≤ dtDepth f := by
  obtain ⟨T, hTdepth, hTeval⟩ := DecisionTree.exists_dtree_of_dtDepth f
  have hmem : dtDepth f ∈ {r : ℕ | ∃ μ : PMF (DecisionTree n),
      (∀ T ∈ μ.support, DecisionTree.depth T ≤ r) ∧
      (∀ x : Fin n → Bool, (2 / 3 : ENNReal) ≤ μ.toOuterMeasure {T | DecisionTree.eval T x = f x})} := by
    dsimp
    use PMF.pure T
    refine ⟨?_, ?_⟩
    · intro T' hT'
      rw [PMF.support_pure, Set.mem_singleton_iff] at hT'
      rw [hT']
      exact hTdepth
    · intro x
      rw [PMF.toOuterMeasure_pure_apply]
      have h : T ∈ {T' | DecisionTree.eval T' x = f x} := by
        dsimp
        exact hTeval x
      rw [if_pos h]
      rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
      norm_num
  exact Nat.sInf_le hmem
