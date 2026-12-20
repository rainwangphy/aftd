import AFTD.Prelude
import AFTD.Kb.Tcs.MSelection
import AFTD.Kb.Tcs.ComparisonTreeSelectsMediocre
import AFTD.Kb.Tcs.ComparisonTree
import AFTD.Kb.Tcs.ComparisonTreeSelectsMediocreLeafZero
import AFTD.Kb.Tcs.ComparisonTreeDepth

/-!
# not_m_selection_lt_zero_zero

Topic: algorithms   Node: c974b327abd5

Provenance: original. Related work: arXiv:2612.27009 Sec. 8

Adding a single extra key does not strictly reduce the worst-case comparison complexity for i = 0 and j = 0, that is, it is not the case that M_{0,0}(2) < M_{0,0}(1).
-/

/-- Adding a single extra key does not strictly reduce comparison complexity for i = 0, j = 0. -/
theorem not_m_selection_lt_zero_zero :
    ¬ (m_selection 0 0 2 < m_selection 0 0 1) := by
  have h_in : 0 ∈ {d | ∃ T : ComparisonTree 1, comparison_tree_selects_mediocre T 0 0 ∧ comparison_tree_depth T = d} :=
    ⟨ComparisonTree.leaf 0, comparison_tree_selects_mediocre_leaf_zero, rfl⟩
  have h_le : m_selection 0 0 1 ≤ 0 :=
    csInf_le (OrderBot.bddBelow _) h_in
  omega
