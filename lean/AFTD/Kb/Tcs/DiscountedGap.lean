import AFTD.Prelude
import AFTD.Kb.Tcs.DiscountedValue

/-!
# discounted_gap

Topic: automata   Node: c0ad49803b91

Provenance: formalization of a published result. Source: arXiv:2612.01332 Section 2

The gap of a finite run of length n with weight sequence w and discount factor lambda is lambda ^ n multiplied by its discounted value discounted_value lambda w n.
-/

/-- The gap of a finite run of length n with weight sequence w and discount factor λ. -/
noncomputable def discounted_gap (lambda : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℝ := lambda ^ n * discounted_value lambda w n
