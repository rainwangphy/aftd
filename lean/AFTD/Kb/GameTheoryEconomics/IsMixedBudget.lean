import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LeftWinsFirst
import AFTD.Kb.GameTheoryEconomics.TwoDigitPartizanGame
import AFTD.Kb.GameTheoryEconomics.RightWinsFirst

/-!
# IsMixedBudget

Topic: combinatorial_games   Node: 454d71c81ab1

Provenance: formalization of a published result. Source: arXiv:2612.33204, Definition 2.2

A function f : ℕ+ → ℤ is a mixed budget for a two-digit partizan octal game G on ℕ+ if f takes both positive and negative values, and for every position M : Multiset ℕ+, if (M.map f).sum > 0 then Left wins (LeftWinsFirst G M ∧ ¬ RightWinsFirst G M), if (M.map f).sum < 0 then Right wins (¬ LeftWinsFirst G M ∧ RightWinsFirst G M), and if (M.map f).sum = 0 then the second player wins (¬ LeftWinsFirst G M ∧ ¬ RightWinsFirst G M).
-/

/-- Predicate asserting that f is a mixed budget on all heap sizes for game G. -/
def IsMixedBudget (G : TwoDigitPartizanGame) (f : ℕ+ → ℤ) : Prop :=
  (∃ a b : ℕ+, 0 < f a ∧ f b < 0) ∧
  ∀ M : Multiset ℕ+,
    (0 < (M.map f).sum → LeftWinsFirst G M ∧ ¬ RightWinsFirst G M) ∧
    ((M.map f).sum < 0 → ¬ LeftWinsFirst G M ∧ RightWinsFirst G M) ∧
    ((M.map f).sum = 0 → ¬ LeftWinsFirst G M ∧ ¬ RightWinsFirst G M)
