import AFTD.Prelude
import AFTD.Kb.Tcs.FormulaIsNice
import AFTD.Kb.Tcs.FormulaAvoidableOn
import AFTD.Kb.Tcs.FormulaAvoidabilityIndex

/-!
# op_3877_avoidable_on_three_index_le_three

Topic: combinatorics   Node: 3ffbad3a71e9

Provenance: helper lemma. arXiv:2612.26006, Section 1

For any type $V$ with decidable equality and any formula $F : Finset (List V)$, if $F$ is nice (formula_is_nice F) and $F$ is avoidable on an alphabet of size three (formula_avoidable_on F 3), then the avoidability index of $F$ is at most three (formula_avoidability_index F ≤ 3).
-/

/-- If a nice formula is avoidable on an alphabet of size three, its avoidability index is at most three. -/
theorem op_3877_avoidable_on_three_index_le_three {V : Type*} [DecidableEq V] (F : Finset (List V)) (hnice : formula_is_nice F) (hav : formula_avoidable_on F 3) : formula_avoidability_index F ≤ 3 := by
  have _ := hnice
  exact sInf_le ⟨3, rfl, hav⟩
