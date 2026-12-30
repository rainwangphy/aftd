import AFTD.Prelude

/-!
# knapsack_is_target_vertex

Topic: integer_programming   Node: 4df8a9dbe10f

Provenance: formalization of a published result. Source: arXiv:2612.44057 Sec. 2

Given a list of rational numbers g and a natural number n, n is a vertex of the concave hull defined by increments g if n = 0, n = g.length, or 0 < n and there exists a proof h : n < g.length such that g[n] < g[n - 1].
-/

/-- A count n is a vertex of the concave target hull with rational increments g if n = 0, n = g.length, or 0 < n < g.length and g[n] < g[n-1]. -/
def knapsack_is_target_vertex (g : List ℚ) (n : ℕ) : Prop := n = 0 ∨ n = g.length ∨ (0 < n ∧ ∃ (h : n < g.length), g[n] < g[n - 1])
