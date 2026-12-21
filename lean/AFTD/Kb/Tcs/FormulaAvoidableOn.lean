import AFTD.Prelude
import AFTD.Kb.Tcs.FormulaWordAvoids

/-!
# formula_avoidable_on

Topic: combinatorics   Node: 788f889c441c

Provenance: formalization of a published result. Source: arXiv:2612.26006 Sec. 1

A formula $F : Finset (List V)$ is avoidable on an alphabet of size $k : ℕ$ if there exists an infinite word $w : ℕ → Fin k$ avoiding $F$ (satisfies formula_word_avoids).
-/

/-- A formula is avoidable on an alphabet of size k if some infinite word on k letters avoids it. -/
def formula_avoidable_on {V : Type*} (F : Finset (List V)) (k : ℕ) : Prop := ∃ w : ℕ → Fin k, formula_word_avoids F w
