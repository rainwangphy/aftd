import AFTD.Prelude
import AFTD.Kb.Optimization.KnapsackIsTargetVertex

/-!
# knapsack_realizes

Topic: integer_programming   Node: 376cf40a8e8e

Provenance: formalization of a published result. Source: arXiv:2612.44057 Sec. 2

Given a list of items with rational values and natural sizes, capacity C : ℕ, and a list of rational increments g, the items realize g at capacity C if every sublist s with total size at most C has total value at most (g.take s.length).sum, and for every n : ℕ such that knapsack_is_target_vertex g n holds, there exists a sublist s with total size at most C, length n, and total value equal to (g.take n).sum.
-/

/-- An item pool realizes rational increments g at capacity C if every feasible sublist obeys the target hull and every vertex is attained. -/
def knapsack_realizes (items : List (ℚ × ℕ)) (C : ℕ) (g : List ℚ) : Prop :=
  (∀ s ∈ items.sublists, (s.map Prod.snd).sum ≤ C → (s.map Prod.fst).sum ≤ (g.take s.length).sum) ∧
  (∀ n : ℕ, knapsack_is_target_vertex g n →
    ∃ s ∈ items.sublists, (s.map Prod.snd).sum ≤ C ∧ s.length = n ∧ (s.map Prod.fst).sum = (g.take n).sum)
