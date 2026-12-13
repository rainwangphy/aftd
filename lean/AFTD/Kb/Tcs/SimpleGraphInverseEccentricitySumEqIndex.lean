import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphInverseEccentricitySum
import AFTD.Kb.Tcs.InverseConnectiveEccentricityIndex

/-!
# simple_graph_inverse_eccentricity_sum_eq_index

Topic: graphs   Node: 583306a7764c

Provenance: helper lemma. Sanity lemma for the definition simple_graph_inverse_eccentricity_sum used to state OP-3543.

For every simple graph G on a finite vertex type with decidable equality and decidable adjacency, simple_graph_inverse_eccentricity_sum G = inverse_connective_eccentricity_index G.
-/

/-- The instance-free index agrees with the knowledge-base inverse connective eccentricity index. -/
theorem simple_graph_inverse_eccentricity_sum_eq_index {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : simple_graph_inverse_eccentricity_sum G = inverse_connective_eccentricity_index G := by
  unfold simple_graph_inverse_eccentricity_sum inverse_connective_eccentricity_index
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]
