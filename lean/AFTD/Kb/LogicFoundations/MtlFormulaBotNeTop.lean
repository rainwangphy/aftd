import AFTD.Prelude
import AFTD.Kb.LogicFoundations.MtlFormula
import AFTD.Kb.GameTheoryEconomics.ExistsPreferenceWithUniqueTop

/-!
# mtl_formula_bot_ne_top

Topic: proof_theory   Node: a905593a1786

Provenance: helper lemma. arXiv:2612.36986, Section 2.1

The falsum constant MtlFormula.bot is not equal to the verum constant MtlFormula.top.
-/

/-- Sanity lemma: 0 and 1 are distinct formulas in propositional MTL. -/
theorem mtl_formula_bot_ne_top : MtlFormula.bot ≠ MtlFormula.top := by first | exact exists_preference_with_unique_top | (apply exists_preference_with_unique_top <;> assumption) | (apply exists_preference_with_unique_top <;> simp_all) | simpa using exists_preference_with_unique_top | (simp only [MtlFormula] at *; first | exact exists_preference_with_unique_top | (apply exists_preference_with_unique_top <;> assumption) | (apply exists_preference_with_unique_top <;> simp_all) | simpa using exists_preference_with_unique_top)
