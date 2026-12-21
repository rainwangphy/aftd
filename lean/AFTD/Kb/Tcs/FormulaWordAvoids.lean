import AFTD.Prelude
import AFTD.Kb.Tcs.FormulaIsOccurrence

/-!
# formula_word_avoids

Topic: combinatorics   Node: 6efd372422bf

Provenance: formalization of a published result. Source: arXiv:2612.26006 Sec. 1

An infinite word $w : ℕ → A$ avoids a formula $F : Finset (List V)$ if there is no substitution $f : V → List A$ that is an occurrence of $F$ in $w$ (satisfies formula_is_occurrence).
-/

/-- An infinite word avoids a formula if no morphism is an occurrence of the formula in the word. -/
def formula_word_avoids {V A : Type*} (F : Finset (List V)) (w : ℕ → A) : Prop := ¬ ∃ f : V → List A, formula_is_occurrence f F w
