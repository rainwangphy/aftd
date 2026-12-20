import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonTreeSelectsMediocre
import AFTD.Kb.Tcs.ComparisonTreeDepth
import AFTD.Kb.Tcs.ComparisonTree

/-!
# m_selection

Topic: algorithms   Node: 4389711fe5ce

Provenance: formalization of a published result. Source: scout/2612-27009-saving-comparisons-with-extra-keys-refuting-frances-yao-s-s.md:164

The worst-case comparison complexity M_{i,j}(n) to select an (i, j)-mediocre element among n distinct keys, defined as the infimum of the depths of all comparison decision trees T on n elements that select an (i, j)-mediocre element.
-/

/-- The minimum worst-case number of comparisons M_{i,j}(n) needed to select an (i, j)-mediocre element among n keys. -/
noncomputable def m_selection (i j n : ℕ) : ℕ := sInf {d | ∃ T : ComparisonTree n, comparison_tree_selects_mediocre T i j ∧ comparison_tree_depth T = d}
