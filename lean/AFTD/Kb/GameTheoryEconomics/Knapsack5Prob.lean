import AFTD.Prelude

/-!
# knapsack5_prob

Topic: mechanism_design   Node: 0c68e1fa6081

Provenance: formalization of a published result. Source: arXiv:2611.33095 Section 3

The rational probability mass function knapsack5_prob : Bool × Bool × Bool → ℚ assigns to each state (a, b, j) the product of (if a then 1 / 3 else 2 / 3), (if b then 1 / 3 else 2 / 3), and (if j then 1 / 100 else 99 / 100).
-/

/-- Rational probability mass function on the 8 states of the five-item knapsack instance. -/
def knapsack5_prob : Bool × Bool × Bool → ℚ := fun (a, b, j) =>
  (if a then 1 / 3 else 2 / 3) *
  (if b then 1 / 3 else 2 / 3) *
  (if j then 1 / 100 else 99 / 100)
