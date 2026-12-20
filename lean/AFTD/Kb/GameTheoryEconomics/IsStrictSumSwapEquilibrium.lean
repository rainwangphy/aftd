import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GraphDeleteEdge
import AFTD.Kb.GameTheoryEconomics.GraphDistSum
import AFTD.Kb.GameTheoryEconomics.GraphSwapEdge
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# is_strict_sum_swap_equilibrium

Topic: equilibria   Node: 9e6b66458d57

Provenance: formalization of a published result. Source: arXiv:2612.27395 Section 1.3

Given a natural number n and a simple graph G on vertices Fin n, is_strict_sum_swap_equilibrium G asserts that for every edge uv in G, deleting uv strictly increases the distance sum graph_dist_sum of u, and for every non-neighbor z with z ≠ u and z ≠ v, swapping uv for uz strictly increases the distance sum of u.
-/

/-- Predicate that graph G on Fin n is a strict sum swap equilibrium. -/
def is_strict_sum_swap_equilibrium {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := (∀ u v, G.Adj u v → graph_dist_sum G u < graph_dist_sum (graph_delete_edge G u v) u) ∧
  (∀ u v z, G.Adj u v → z ≠ u → z ≠ v → ¬ G.Adj u z →
    graph_dist_sum G u < graph_dist_sum (graph_swap_edge G u v z) u)
