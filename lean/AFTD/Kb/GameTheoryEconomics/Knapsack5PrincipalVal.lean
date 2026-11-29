import AFTD.Prelude

/-!
# knapsack5_principal_val

Topic: mechanism_design   Node: e950e5cc8cce

Provenance: formalization of a published result. Source: arXiv:2611.33095 Section 3

The function knapsack5_principal_val : Bool × Bool × Bool → Fin 5 → ℝ maps an uncurried state tuple (a, b, j) and an item i : Fin 5 to the real principal valuation: (if a then 9 else 0) for item 0, (if b then 9 else 0) for item 1, 3 for item 2, 10 for item 3, and (if j then 900 else 0) for item 4.
-/

/-- Principal item values in each state. -/
def knapsack5_principal_val : Bool × Bool × Bool → Fin 5 → ℝ := fun (a, b, j) i => match i with
  | 0 => if a then 9 else 0
  | 1 => if b then 9 else 0
  | 2 => 3
  | 3 => 10
  | _ => if j then 900 else 0
