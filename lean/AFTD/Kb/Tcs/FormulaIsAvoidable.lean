import AFTD.Prelude
import AFTD.Kb.Tcs.FormulaAvoidableOn

/-!
# formula_is_avoidable

Topic: combinatorics   Node: 65dcc507f072

Provenance: formalization of a published result. Source: arXiv:2612.26006 Sec. 1

A formula $F : Finset (List V)$ is avoidable if there exists some alphabet size $k : ℕ$ such that $F$ is avoidable on $k$ (satisfies formula_avoidable_on).
-/

/-- A formula is avoidable if it is avoidable on some finite alphabet size. -/
def formula_is_avoidable {V : Type*} (F : Finset (List V)) : Prop := ∃ k : ℕ, formula_avoidable_on F k
