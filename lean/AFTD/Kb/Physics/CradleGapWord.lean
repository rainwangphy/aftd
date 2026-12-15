import AFTD.Prelude

/-!
# cradle_gap_word

Topic: classical_mechanics   Node: 52647468acf2

Provenance: formalization of a published result. Source: arXiv:2507.18872, Optimising Perfect Quantum State Transfer for Timing Insensitivity

A gap word of length n bounded by D is a sequence of n odd natural numbers, each at most D.
-/

/-- A gap word of length n has odd entries at most D. -/
def cradle_gap_word (n D : ℕ) (g : Fin n → ℕ) : Prop := ∀ i : Fin n, Odd (g i) ∧ g i ≤ D
