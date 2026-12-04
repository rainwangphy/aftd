import AFTD.Prelude
import AFTD.Kb.Tcs.DecisionTreeDepth
import AFTD.Kb.Tcs.DecisionTreeEval
import AFTD.Kb.Tcs.DecisionTree

/-!
# randomized_query_complexity

Topic: complexity_basics   Node: f3ef9b3cc3ce

Provenance: formalization of a published result. Source: arXiv:2612.04325, Sec. 1

The bounded-error randomized query complexity R(f) of a Boolean function f is the minimum query depth r of a randomized decision tree (a probability mass function over deterministic decision trees of depth at most r) that outputs f(x) with probability at least 2/3 on every input x.
-/

/-- The bounded-error randomized query complexity R(f) of a Boolean function f is the minimum query depth of a randomized decision tree computing f with error at most 1/3. -/
noncomputable def randomized_query_complexity {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ := sInf {r : ℕ | ∃ μ : PMF (DecisionTree n),
    (∀ T ∈ μ.support, DecisionTree.depth T ≤ r) ∧
    (∀ x : Fin n → Bool, (2 / 3 : ENNReal) ≤ μ.toOuterMeasure {T | DecisionTree.eval T x = f x})}
