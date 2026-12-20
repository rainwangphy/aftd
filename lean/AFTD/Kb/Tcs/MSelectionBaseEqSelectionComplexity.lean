import AFTD.Prelude
import AFTD.Kb.Tcs.MSelection
import AFTD.Kb.Tcs.ComparisonSelectionComplexity
import AFTD.Kb.Tcs.ComparisonTreeSelectsMediocreEqSelectsRank
import AFTD.Kb.Tcs.ComparisonTreeSelectsRank
import AFTD.Kb.Tcs.ComparisonTreeSelectsMediocre
import AFTD.Kb.Tcs.ComparisonTree
import AFTD.Kb.Tcs.ComparisonTreeDepth

/-!
# m_selection_base_eq_selection_complexity

Topic: algorithms   Node: 90216df635a8

Provenance: formalization of a published result. Source: scout/2612-27009-saving-comparisons-with-extra-keys-refuting-frances-yao-s-s.md:171

The worst-case comparison complexity M_{i,j}(i+j+1) of selecting an (i, j)-mediocre element from the minimum input size i + j + 1 equals the comparison selection complexity of the element of 0-based rank j.
-/

/-- On the minimal input size i + j + 1, M_{i,j}(i+j+1) equals the comparison selection complexity of rank j. -/
theorem m_selection_base_eq_selection_complexity (i j : ℕ) :
    m_selection i j (i + j + 1) = comparison_selection_complexity (⟨j, by omega⟩ : Fin (i + j + 1)) := by
  unfold m_selection comparison_selection_complexity
  congr 1
  ext d
  constructor
  · rintro ⟨T, hT, hd⟩
    exact ⟨T, (comparison_tree_selects_mediocre_eq_selects_rank i j T).mp hT, hd⟩
  · rintro ⟨T, hT, hd⟩
    exact ⟨T, (comparison_tree_selects_mediocre_eq_selects_rank i j T).mpr hT, hd⟩
