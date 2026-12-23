import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMixedBudget
import AFTD.Kb.GameTheoryEconomics.TwoDigitPartizanGame

/-!
# IsCompleteBudgetary

Topic: combinatorial_games   Node: dee9e32b5238

Provenance: formalization of a published result. Source: arXiv:2612.33204, Definition 2.2

A two-digit partizan octal game G is complete budgetary if there exists a function f : ℕ+ → ℤ such that IsMixedBudget G f holds.
-/

/-- A two-digit partizan octal game is complete budgetary if there exists a mixed budget on all heap sizes. -/
def IsCompleteBudgetary (G : TwoDigitPartizanGame) : Prop := ∃ f : ℕ+ → ℤ, IsMixedBudget G f
