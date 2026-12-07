import AFTD.Prelude
import AFTD.Kb.Tcs.DecisionTree
import AFTD.Kb.Tcs.DecisionTreeLeafWeight

/-!
# DecisionTree.potential

Topic: complexity_basics   Node: 496fc442f1db

Provenance: formalization of a published result. Source: arXiv:2612.04325, eq. (10)

For any base B and any deterministic decision tree T on n variables, the logarithmic potential Φ_B(T) is defined as log_{2B}(W_B(T)), where W_B(T) is the leaf weight DecisionTree.leafWeight B T.
-/

/-- The logarithmic potential Φ_B(T) = log_{2B} W_B(T) of a decision tree with base B. -/
noncomputable def DecisionTree.potential {n : ℕ} (B : ℝ) (T : DecisionTree n) : ℝ := Real.logb (2 * B) (T.leafWeight B)
