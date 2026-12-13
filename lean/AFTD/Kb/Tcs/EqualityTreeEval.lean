import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonDecisionTree

/-!
# equalityTreeEval

Topic: algorithms   Node: 9a952f8d5db1

Provenance: formalization of a published result. Source: arXiv:2612.09448, Section 2

The evaluation of a comparison decision tree T on a coloring chi of Fin n using equality comparisons at each branch, following the left subtree on equality and the right subtree on inequality.
-/

/-- Evaluation of a comparison decision tree using equality comparisons on an input coloring. -/
def equalityTreeEval {n : ℕ} {β : Type} {C : Type*} [DecidableEq C] (T : ComparisonDecisionTree n β) (χ : Fin n → C) : β := match T with
  | .leaf b => b
  | .branch i j l r =>
      if χ i = χ j then equalityTreeEval l χ else equalityTreeEval r χ
