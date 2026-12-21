import AFTD.Prelude
import AFTD.Kb.Tcs.FormulaIsFactor

/-!
# formula_is_occurrence

Topic: combinatorics   Node: db35cba4ed80

Provenance: formalization of a published result. Source: arXiv:2612.26006 Sec. 1

A substitution $f : V → List A$ is an occurrence of a formula $F : Finset (List V)$ in an infinite word $w : ℕ → A$ if $f(v) \ne []$ for all $v : V$, and for every fragment list $P \in F$, the concatenated word $P.flatMap f$ is a factor of $w$ (satisfies formula_is_factor).
-/

/-- A morphism f is an occurrence of a formula F in an infinite word w if f is nonerasing and every fragment under f is a factor of w. -/
def formula_is_occurrence {V A : Type*} (f : V → List A) (F : Finset (List V)) (w : ℕ → A) : Prop := (∀ v : V, f v ≠ []) ∧ ∀ P ∈ F, formula_is_factor (P.flatMap f) w
