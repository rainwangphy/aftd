import AFTD.Prelude
import AFTD.Kb.Optimization.KnapsackRealizes

/-!
# knapsack_hull_admissible

Topic: integer_programming   Node: 712667d47807

Provenance: formalization of a published result. Source: arXiv:2612.44057 Sec. 2

Given lists of rational numbers h and ρ and a rational number X, X is admissible for (h, ρ) if there exist a list of items with non-negative rational values and positive natural sizes and natural capacities R < D such that the items realize X :: h at capacity D and X :: ρ at capacity R.
-/

/-- A rational value X is admissible for lists (h, rho) if there is an instance realizing X :: h at D and X :: rho at R with R < D. -/
def knapsack_hull_admissible (h ρ : List ℚ) (X : ℚ) : Prop :=
  ∃ (items : List (ℚ × ℕ)) (R D : ℕ),
    R < D ∧
    (∀ x ∈ items, 0 ≤ x.1) ∧
    (∀ x ∈ items, 0 < x.2) ∧
    knapsack_realizes items D (X :: h) ∧
    knapsack_realizes items R (X :: ρ)
