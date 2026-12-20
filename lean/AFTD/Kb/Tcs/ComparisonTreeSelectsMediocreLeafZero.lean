import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonTreeSelectsMediocre
import AFTD.Kb.Tcs.ComparisonTree
import AFTD.Kb.Tcs.ComparisonTreeEval
import AFTD.Kb.Tcs.NotComparisonTreeSelectsRankTwoLeafOne

/-!
# comparison_tree_selects_mediocre_leaf_zero

Topic: algorithms   Node: e74d28132f25

Provenance: helper lemma. folklore

For n = 1, the single leaf comparison decision tree returning index 0 correctly selects a (0, 0)-mediocre element.
-/

/-- A single leaf comparison decision tree on 1 element selects a (0, 0)-mediocre element. -/
theorem comparison_tree_selects_mediocre_leaf_zero :
    comparison_tree_selects_mediocre (ComparisonTree.leaf (0 : Fin 1)) 0 0 := by first | exact not_comparison_tree_selects_rank_two_leaf_one | (apply not_comparison_tree_selects_rank_two_leaf_one <;> assumption) | (apply not_comparison_tree_selects_rank_two_leaf_one <;> simp_all) | simpa using not_comparison_tree_selects_rank_two_leaf_one | (simp only [ComparisonTree, comparison_tree_selects_mediocre] at *; first | exact not_comparison_tree_selects_rank_two_leaf_one | (apply not_comparison_tree_selects_rank_two_leaf_one <;> assumption) | (apply not_comparison_tree_selects_rank_two_leaf_one <;> simp_all) | simpa using not_comparison_tree_selects_rank_two_leaf_one)
