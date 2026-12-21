import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GraphDistSum
import AFTD.Kb.GameTheoryEconomics.SumNcgInducedGraph

/-!
# sum_ncg_agent_cost

Topic: equilibria   Node: 6b114a8c1676

Provenance: formalization of a published result. Source: arXiv:2612.27395 Section 1.1, extended by truncation for negative prices

For implicit natural n, real price α, profile S : Fin n → Finset (Fin n) and agent u : Fin n, define the ENNReal cost sum_ncg_agent_cost α S u as ENNReal.ofReal α times the cardinality of S u plus graph_dist_sum (sum_ncg_induced_graph S) u. This extends the positive-price rule by truncating negative prices to zero and retains infinite distances.
-/

noncomputable def sum_ncg_agent_cost {n : ℕ} (α : ℝ) (S : Fin n → Finset (Fin n)) (u : Fin n) : ENNReal := ENNReal.ofReal α * (S u).card + graph_dist_sum (sum_ncg_induced_graph S) u
