import AFTD.Prelude

/-!
# knapsack5_weight

Topic: mechanism_design   Node: 82c22d7f0e2b

Provenance: formalization of a published result. Source: arXiv:2611.33095 Section 3

In the five-item knapsack instance of arXiv:2611.33095 Section 3, the items have weights: item 0 (A) has weight 1, item 1 (B) has weight 2, item 2 (E) has weight 2, item 3 (C) has weight 3, and item 4 (J) has weight 3.
-/

/-- Item weights for the 5-item knapsack instance. -/
def knapsack5_weight : Fin 5 → ℕ := fun i => match i with
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 3
  | _ => 3
