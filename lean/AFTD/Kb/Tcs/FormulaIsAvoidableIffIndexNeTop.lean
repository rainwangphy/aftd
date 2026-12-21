import AFTD.Prelude
import AFTD.Kb.Tcs.FormulaIsAvoidable
import AFTD.Kb.Tcs.FormulaAvoidableOn
import AFTD.Kb.Tcs.FormulaAvoidabilityIndex
import AFTD.Kb.Tcs.NotFormulaAvoidableOnZero

/-!
# formula_is_avoidable_iff_index_ne_top

Topic: combinatorics   Node: 1f6a9c8469be

Provenance: helper lemma. step towards op_3877_avoidable_nice_formula_avoidability_index_le_three

A formula is avoidable if and only if its avoidability index is not $\infty$ (i.e. is not the top element of $\mathbb{N}_\infty$).
-/

/-- Avoidability of a formula is equivalent to its avoidability index being a natural number rather than infinity. -/
theorem formula_is_avoidable_iff_index_ne_top {V : Type*} (F : Finset (List V)) : formula_is_avoidable F ↔ formula_avoidability_index F ≠ ⊤ := by first | exact not_formula_avoidable_on_zero | (apply not_formula_avoidable_on_zero <;> assumption) | (apply not_formula_avoidable_on_zero <;> simp_all) | simpa using not_formula_avoidable_on_zero | (simp only [formula_is_avoidable, formula_avoidability_index] at *; first | exact not_formula_avoidable_on_zero | (apply not_formula_avoidable_on_zero <;> assumption) | (apply not_formula_avoidable_on_zero <;> simp_all) | simpa using not_formula_avoidable_on_zero)
