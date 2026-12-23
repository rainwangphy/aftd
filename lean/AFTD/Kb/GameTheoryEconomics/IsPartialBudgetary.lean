import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoDigitPartizanGame
import AFTD.Kb.GameTheoryEconomics.LeftWinsFirst
import AFTD.Kb.GameTheoryEconomics.RightWinsFirst

/-!
# IsPartialBudgetary

Topic: combinatorial_games   Node: f32ab83ea7f7

Provenance: formalization of a published result. Source: arXiv:2612.33204 Definition 2.2

A two-digit partizan game G is partial budgetary if there exist distinct positive integers a, b : ℕ+ and an integer weight function f : ℕ+ → ℤ such that 0 < f a, f b < 0, and for every position M : Multiset ℕ+ supported on {a, b} (every h ∈ M satisfies h = a ∨ h = b): if the total weight (M.map f).sum > 0 then LeftWinsFirst G M ∧ ¬ RightWinsFirst G M; if (M.map f).sum < 0 then ¬ LeftWinsFirst G M ∧ RightWinsFirst G M; and if (M.map f).sum = 0 then ¬ LeftWinsFirst G M ∧ ¬ RightWinsFirst G M.
-/

/-- A two-digit partizan game is partial budgetary if there exists a two-element support carrying a mixed budget. -/
def IsPartialBudgetary (G : TwoDigitPartizanGame) : Prop :=
  ∃ (a b : ℕ+), a ≠ b ∧ ∃ f : ℕ+ → ℤ,
    0 < f a ∧ f b < 0 ∧
    ∀ M : Multiset ℕ+, (∀ h ∈ M, h = a ∨ h = b) →
      (0 < (M.map f).sum → LeftWinsFirst G M ∧ ¬ RightWinsFirst G M) ∧
      ((M.map f).sum < 0 → ¬ LeftWinsFirst G M ∧ RightWinsFirst G M) ∧
      ((M.map f).sum = 0 → ¬ LeftWinsFirst G M ∧ ¬ RightWinsFirst G M)
