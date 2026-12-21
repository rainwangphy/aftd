import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumNcgAgentCost
import AFTD.Kb.GameTheoryEconomics.SumNcgInducedGraph
import AFTD.Kb.GameTheoryEconomics.GraphDistSum

/-!
# sum_ncg_agent_cost_no_purchases

Topic: equilibria   Node: 76cd4fde1a01

Provenance: helper lemma. arXiv:2612.27395 Proposition 2.2, helper for Proposition 2.2

An agent buying no links pays exactly the distance sum.
-/

theorem sum_ncg_agent_cost_no_purchases {n : ℕ} (α : ℝ) (S : Fin n → Finset (Fin n)) (u : Fin n) (hu : S u = ∅) :
    sum_ncg_agent_cost α S u = graph_dist_sum (sum_ncg_induced_graph S) u := by
  simp [sum_ncg_agent_cost, hu]
