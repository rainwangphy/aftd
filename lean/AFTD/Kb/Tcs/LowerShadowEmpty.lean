import AFTD.Prelude
import AFTD.Kb.Tcs.LowerShadow

/-!
# lower_shadow_empty

Topic: combinatorics   Node: ce88d5f243c9

Provenance: helper lemma. arXiv:2612.34910, Section 1

For any natural number j, the lower shadow at level j of the empty family is empty.
-/

/-- The lower shadow of the empty family is empty. -/
theorem lower_shadow_empty {α : Type*} [DecidableEq α] [Fintype α] (j : ℕ) :
    lower_shadow j (∅ : Finset (Finset α)) = ∅ := by
  unfold lower_shadow
  simp
