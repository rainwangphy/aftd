import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# projective_plane_order_ge_three_two_turn_gain_one_bound

Topic: combinatorial_games   Node: 8ee7b07e08db

Provenance: formalization of a published result. Source: arXiv:2611.38026 Section 4

For every integer q at least 3, the order 2*(q^2 + q + 1) of the bipartite incidence graph of a projective plane of order q strictly exceeds 4*(q + 1) + 2.
-/

/-- For q ≥ 3, the order 2(q^2+q+1) of the bipartite incidence graph strictly exceeds 4(q+1)+2. -/
theorem projective_plane_order_ge_three_two_turn_gain_one_bound (q : ℕ) (hq : 3 ≤ q) :
    4 * (q + 1) + 2 < 2 * (q ^ 2 + q + 1) := by
  nlinarith
