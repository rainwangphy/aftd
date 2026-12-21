import AFTD.Prelude
import AFTD.Kb.Tcs.FormulaIsNice

/-!
# formula_is_nice_singleton_square

Topic: combinatorics   Node: d626986e37cd

Provenance: helper lemma. folklore

The singleton formula $\{[(0 : Fin 1), 0]\} : Finset (List (Fin 1))$ is nice (satisfies formula_is_nice).
-/

/-- The singleton formula containing only [0, 0] on Fin 1 is nice. -/
theorem formula_is_nice_singleton_square : formula_is_nice ({[(0 : Fin 1), 0]} : Finset (List (Fin 1))) := by
  intro v
  fin_cases v
  exact ⟨[0, 0], by simp, by decide⟩
