import AFTD.Prelude

/-!
# discounted_value

Topic: automata   Node: 7817eea04214

Provenance: formalization of a published result. Source: arXiv:2612.01332 Section 2

The discounted value of the first n transitions of a weight sequence w with discount factor lambda is the sum over i from 0 to n - 1 of w i / lambda ^ i.
-/

/-- The discounted sum (value) of the first n transitions of a run with weight sequence w and discount factor λ. -/
noncomputable def discounted_value (lambda : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, w i / lambda ^ i
