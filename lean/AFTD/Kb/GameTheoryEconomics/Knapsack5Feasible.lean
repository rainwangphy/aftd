import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Knapsack5Weight

/-!
# knapsack5_feasible

Topic: mechanism_design   Node: 8eefb6586c55

Provenance: formalization of a published result. Source: arXiv:2611.33095 Section 3

A subset of items in Fin 5 is feasible in the knapsack instance if the sum of its item weights does not exceed the knapsack capacity of 3.
-/

open scoped BigOperators in
/-- Feasibility predicate for knapsack of capacity 3. -/
def knapsack5_feasible (S : Finset (Fin 5)) : Prop := ∑ i ∈ S, knapsack5_weight i ≤ 3
