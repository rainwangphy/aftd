import AFTD.Prelude

/-!
# discounted_infinite_value

Topic: automata   Node: 443efcfc67a9

Provenance: formalization of a published result. Source: arXiv:2612.01332 Section 2

The infinite discounted value of an infinite weight sequence w with discount factor lambda is the infinite sum over i of w i / lambda ^ i.
-/

/-- The infinite discounted sum (value) of an infinite weight sequence w with discount factor λ. -/
noncomputable def discounted_infinite_value (lambda : ℝ) (w : ℕ → ℝ) : ℝ := ∑' i : ℕ, w i / lambda ^ i
