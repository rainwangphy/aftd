import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonDecisionTreeEval
import AFTD.Kb.Tcs.ComparisonDecisionTreeDepth
import AFTD.Kb.Tcs.ComparisonDecisionTree
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# comparison_tree_map_outputs

Topic: algorithms   Node: b06d369acd05

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; formalization of the one-point-sum comparison adversary.

Applying a function to the outputs of a comparison tree gives a comparison tree of the same depth whose output on each real-valued input is the image of the original output.
-/

theorem comparison_tree_map_outputs {n : ℕ} {A B : Type}
    (f : A → B) (t : ComparisonDecisionTree n A) :
    ∃ q : ComparisonDecisionTree n B,
      comparison_decision_tree_depth q = comparison_decision_tree_depth t ∧
      ∀ v : Fin n → ℝ, comparison_decision_tree_eval v q = f (comparison_decision_tree_eval v t) := by
  classical
  induction t with
  | leaf x => exact ⟨.leaf (f x),rfl,fun _ => rfl⟩
  | branch i j l r hl hr =>
    obtain ⟨ql,dl,el⟩ := hl
    obtain ⟨qr,dr,er⟩ := hr
    refine ⟨.branch i j ql qr,?_,?_⟩
    · simp [comparison_decision_tree_depth,dl,dr]
    · intro v
      by_cases h : v i < v j <;> simp [comparison_decision_tree_eval,h,el,er]
