import AFTD.Prelude
import AFTD.Kb.Tcs.DecisionTreeLeafWeight
import AFTD.Kb.Tcs.DecisionTree

/-!
# DecisionTree.leafWeight_pos

Topic: complexity_basics   Node: 42bfefae7c71

Provenance: helper lemma. arXiv:2612.04325, Section 3

For any positive real base B > 0 and any decision tree T on n variables, the leaf weight W_B(T) is strictly positive.
-/

/-- The leaf weight of any decision tree is strictly positive when the base B is positive. -/
lemma DecisionTree.leafWeight_pos {n : ℕ} {B : ℝ} (hB : 0 < B) (T : DecisionTree n) :
    0 < T.leafWeight B := by
  induction T with
  | leaf b =>
    simp [DecisionTree.leafWeight]
  | branch i lo hi ih_lo ih_hi =>
    simp only [DecisionTree.leafWeight]
    exact mul_pos hB (add_pos ih_lo ih_hi)
