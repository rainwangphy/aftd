import AFTD.Prelude
import AFTD.Kb.Tcs.FormulaIsNice

/-!
# not_formula_is_nice_singleton_single

Topic: combinatorics   Node: e5b7961f2e91

Provenance: helper lemma. folklore

The singleton formula $\{[(0 : Fin 1)]\} : Finset (List (Fin 1))$ is not nice (does not satisfy formula_is_nice).
-/

/-- The singleton formula containing only [0] on Fin 1 is not nice. -/
theorem not_formula_is_nice_singleton_single : ¬ formula_is_nice ({[(0 : Fin 1)]} : Finset (List (Fin 1))) := by
  intro h
  have ⟨P, hP, hlen⟩ := h 0
  simp only [Finset.mem_singleton] at hP
  subst hP
  revert hlen
  decide
