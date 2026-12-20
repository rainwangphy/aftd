import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonTreeSelectsMediocre
import AFTD.Kb.Tcs.ComparisonTreeSelectsRank
import AFTD.Kb.Tcs.ComparisonTreeEval
import AFTD.Kb.Tcs.ComparisonTree

/-!
# comparison_tree_selects_mediocre_eq_selects_rank

Topic: algorithms   Node: 34cccec46aa7

Provenance: formalization of a published result. Source: scout/2612-27009-saving-comparisons-with-extra-keys-refuting-frances-yao-s-s.md:169

On an input of the minimum size n = i + j + 1, a comparison decision tree selects an (i, j)-mediocre element if and only if it correctly selects the element of 0-based rank j.
-/

/-- On the minimal input size i + j + 1, selecting an (i, j)-mediocre element is equivalent to selecting rank j. -/
theorem comparison_tree_selects_mediocre_eq_selects_rank (i j : ℕ) (T : ComparisonTree (i + j + 1)) :
    comparison_tree_selects_mediocre T i j ↔
    comparison_tree_selects_rank T (⟨j, by omega⟩ : Fin (i + j + 1)) := by
  constructor
  · intro h σ
    have hσ := h σ
    rcases hσ with ⟨hlo, hhi⟩
    apply Fin.ext
    dsimp
    omega
  · intro h σ
    have hσ := h σ
    have hv : (σ (comparison_tree_eval (⇑σ) T)).val = j := by
      have := congrArg Fin.val hσ
      simpa using this
    constructor
    · omega
    · omega
