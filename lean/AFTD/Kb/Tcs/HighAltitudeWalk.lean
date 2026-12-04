import AFTD.Prelude

/-!
# high_altitude_walk

Topic: combinatorics   Node: d872e9e16ea2

Provenance: formalization of a published result. Source: arXiv:2612.03291 §1.4

A walk is a function u from non-negative integers to integers where every consecutive step changes by +1 or -1.
-/

/-- A ±1 walk on the integers with step size 1. -/
def high_altitude_walk (u : ℕ → ℤ) : Prop := ∀ t : ℕ, u (t + 1) = u t + 1 ∨ u (t + 1) = u t - 1
