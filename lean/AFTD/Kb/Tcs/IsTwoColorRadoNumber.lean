import AFTD.Prelude
import AFTD.Kb.Tcs.TwoColorForced

/-!
# is_two_color_rado_number

Topic: combinatorics   Node: 0b4d14cec89c

Provenance: formalization of a published result. Source: arXiv:2611.40205 Definition 1.1

Given a ternary relation E : ℕ → ℕ → ℕ → Prop on natural numbers and a natural number R : ℕ, is_two_color_rado_number E R is the proposition that two_color_forced E R holds and for every natural number M < R, two_color_forced E M does not hold.
-/

/-- R is the least natural number such that two_color_forced E R holds. -/
def is_two_color_rado_number (E : ℕ → ℕ → ℕ → Prop) (R : ℕ) : Prop :=
  two_color_forced E R ∧ ∀ M < R, ¬ two_color_forced E M
