import AFTD.Prelude

/-!
# knapsack5_agent_val

Topic: mechanism_design   Node: 78b0cd188d64

Provenance: formalization of a published result. Source: arXiv:2611.33095 Section 3

Agent valuations in the five-item knapsack instance with parameter eta: item 0 (A) has value 3, item 1 (B) has value 2, item 2 (E) has value 4, item 3 (C) has value 8, and item 4 (J) has value eta.
-/

/-- Agent item values parameterized by eta. -/
def knapsack5_agent_val (η : ℝ) : Fin 5 → ℝ := fun i => match i with
  | 0 => 3
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | _ => η
