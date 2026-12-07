import AFTD.Prelude
import AFTD.Kb.Tcs.DecisionTreePotential
import AFTD.Kb.Tcs.DecisionTreeLeafWeight
import AFTD.Kb.Tcs.DecisionTree

/-!
# DecisionTree.potential_leaf

Topic: complexity_basics   Node: c50eabb16f59

Provenance: formalization of a published result. Source: arXiv:2612.04325, line 215

For any natural number n, any base B, and any bit b, the decision tree potential of a leaf tree is zero: Φ_B(leaf(b)) = 0.
-/

/-- The logarithmic potential of a leaf decision tree is zero. -/
lemma DecisionTree.potential_leaf {n : ℕ} (B : ℝ) (b : Bool) :
    DecisionTree.potential B (DecisionTree.leaf (n := n) b) = 0 := by
  simp [DecisionTree.potential, DecisionTree.leafWeight]
