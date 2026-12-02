import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonDecisionTreeEval
import AFTD.Kb.Tcs.ComparisonDecisionTree
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# comparison_decision_tree_eval_positive_affine

Topic: algorithms   Node: c9cc7b6cded5

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; separated-interval comparison adversary.

A comparison decision tree evaluates to the same output after any positive affine transformation of all input weights.
-/

open scoped Classical
open Finset

theorem comparison_decision_tree_eval_positive_affine {m : ℕ} {β : Type} (t : ComparisonDecisionTree m β)
    (v : Fin m → ℝ) (a b : ℝ) (ha : 0 < a) :
    comparison_decision_tree_eval (fun i => a * v i + b) t = comparison_decision_tree_eval v t := by
  induction t with
  | leaf x => rfl
  | branch i j l r ihl ihr =>
    have iff : (a * v i + b < a * v j + b) ↔ v i < v j := by
      constructor <;> intro h <;> nlinarith
    simp only [comparison_decision_tree_eval, iff, ihl, ihr]
