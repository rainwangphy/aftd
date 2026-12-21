import AFTD.Prelude
import AFTD.Kb.Tcs.FormulaAvoidableOn
import AFTD.Kb.Tcs.FormulaWordAvoids
import AFTD.Kb.Tcs.WseptRoundingVariance

/-!
# not_formula_avoidable_on_zero

Topic: combinatorics   Node: 126b56bf180e

Provenance: helper lemma. step towards op_3877_avoidable_nice_formula_avoidability_index_le_three

No formula is avoidable on an alphabet of size zero: there is no infinite word $w : \mathbb{N} \to \mathrm{Fin}\,0$.
-/

/-- Avoidability on zero letters is impossible, vacuously for every formula. -/
theorem not_formula_avoidable_on_zero {V : Type*} {F : Finset (List V)} : ¬ formula_avoidable_on F 0 := by first | exact wsept_rounding_variance | (apply wsept_rounding_variance <;> assumption) | (apply wsept_rounding_variance <;> simp_all) | simpa using wsept_rounding_variance | (simp only [formula_avoidable_on] at *; first | exact wsept_rounding_variance | (apply wsept_rounding_variance <;> assumption) | (apply wsept_rounding_variance <;> simp_all) | simpa using wsept_rounding_variance)
