import AFTD.Prelude
import AFTD.Kb.Optimization.ListIsPosNonincreasing
import AFTD.Kb.Optimization.ListIsDominantPair
import AFTD.Kb.Optimization.KnapsackHullAdmissible

/-!
# knapsack_hull_total_increment_sufficient

Topic: integer_programming   Node: 56f0b941c46b

Provenance: formalization of a published result. Source: arXiv:2612.44057 Sec. 6, open question 4

For natural numbers p and q, the total increment suffices for admissibility if for all lists of rational numbers h of length p and ρ of length q such that list_is_pos_nonincreasing h, list_is_pos_nonincreasing ρ, and list_is_dominant_pair h ρ hold, every rational number X with h.sum ≤ X satisfies knapsack_hull_admissible h ρ X.
-/

/-- For lengths p and q, the total increment suffices if every rational X >= sum h is admissible for every dominant pair (h, rho). -/
def knapsack_hull_total_increment_sufficient (p q : ℕ) : Prop :=
  ∀ (h ρ : List ℚ),
    h.length = p →
    ρ.length = q →
    list_is_pos_nonincreasing h →
    list_is_pos_nonincreasing ρ →
    list_is_dominant_pair h ρ →
    ∀ X : ℚ, h.sum ≤ X → knapsack_hull_admissible h ρ X
