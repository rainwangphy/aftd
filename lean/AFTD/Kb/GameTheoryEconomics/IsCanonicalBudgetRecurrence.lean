import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoDigitPartizanGame
import AFTD.Kb.GameTheoryEconomics.HeapOptions

/-!
# IsCanonicalBudgetRecurrence

Topic: combinatorial_games   Node: 97458fca8392

Provenance: formalization of a published result. Source: arXiv:2612.33204, Definition 2.4

A function f : ℕ+ → ℤ satisfies the canonical budget recurrence for a two-digit partizan octal game G if for every heap size a : ℕ+, every Left option R on a satisfies (R.map f).sum + 1 ≤ f a, every Right option R on a satisfies f a ≤ (R.map f).sum - 1, and whenever f a > 0 Left achieves (R.map f).sum + 1 = f a on some option, while whenever f a < 0 Right achieves (R.map f).sum - 1 = f a on some option.
-/

/-- The canonical budget recurrence on heap sizes for a two-digit partizan octal game. -/
def IsCanonicalBudgetRecurrence (G : TwoDigitPartizanGame) (f : ℕ+ → ℤ) : Prop :=
  ∀ a : ℕ+,
    (∀ R ∈ heap_options G.left_d0 G.left_d1 G.left_d2 a, (R.map f).sum + 1 ≤ f a) ∧
    (∀ R ∈ heap_options G.right_d0 G.right_d1 G.right_d2 a, f a ≤ (R.map f).sum - 1) ∧
    (0 < f a → ∃ R ∈ heap_options G.left_d0 G.left_d1 G.left_d2 a, (R.map f).sum + 1 = f a) ∧
    (f a < 0 → ∃ R ∈ heap_options G.right_d0 G.right_d1 G.right_d2 a, (R.map f).sum - 1 = f a)
