import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonTreeSelectsMediocre
import AFTD.Kb.Tcs.ComparisonTree
import AFTD.Kb.Tcs.ComparisonTreeEval

/-!
# not_comparison_tree_selects_mediocre_leaf_zero_one

Topic: algorithms   Node: ca0beb0b4de8

Provenance: helper lemma. folklore

For n = 2, the single leaf comparison decision tree returning index 0 does not select a (0, 1)-mediocre element.
-/

/-- A single leaf comparison decision tree on 2 elements does not select a (0, 1)-mediocre element. -/
theorem not_comparison_tree_selects_mediocre_leaf_zero_one :
    ¬ comparison_tree_selects_mediocre (ComparisonTree.leaf (0 : Fin 2)) 0 1 := by
  intro h
  have h1 := (h (Equiv.refl (Fin 2))).1
  simp [comparison_tree_eval] at h1
