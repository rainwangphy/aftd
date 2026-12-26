import AFTD.Prelude
import AFTD.Kb.Tcs.IsSidon

/-!
# not_is_sidon_one_two_three_four

Topic: combinatorics   Node: 3fc88f37b6af

Provenance: helper lemma. folklore

The set {1, 2, 3, 4} of natural numbers is not a Sidon set.
-/

/-- The set {1, 2, 3, 4} is not a Sidon set. -/
theorem not_is_sidon_one_two_three_four : ¬ IsSidon ({1, 2, 3, 4} : Finset ℕ) := by
  intro h
  have := h 1 (by decide) 4 (by decide) 2 (by decide) 3 (by decide) rfl
  rcases this with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
