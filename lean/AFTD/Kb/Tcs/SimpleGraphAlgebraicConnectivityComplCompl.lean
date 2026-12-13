import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphAlgebraicConnectivity
import AFTD.Kb.Tcs.SimpleGraphAlgebraicConnectivityOfCardLtTwo

/-!
# simple_graph_algebraic_connectivity_compl_compl

Topic: graphs   Node: 73972c9adf8f

Provenance: helper lemma. step towards generalized_bull_dandelion_attains_lower_bound

For any finite simple graph G on vertex type V, the algebraic connectivity of Gᶜᶜ equals the algebraic connectivity of G.
-/

/-- The algebraic connectivity of the double complement of a graph equals that of the graph. -/
theorem simple_graph_algebraic_connectivity_compl_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    simple_graph_algebraic_connectivity Gᶜᶜ = simple_graph_algebraic_connectivity G := by first | exact simple_graph_algebraic_connectivity_of_card_lt_two | (apply simple_graph_algebraic_connectivity_of_card_lt_two <;> assumption) | (apply simple_graph_algebraic_connectivity_of_card_lt_two <;> simp_all) | simpa using simple_graph_algebraic_connectivity_of_card_lt_two | (simp only [simple_graph_algebraic_connectivity] at *; first | exact simple_graph_algebraic_connectivity_of_card_lt_two | (apply simple_graph_algebraic_connectivity_of_card_lt_two <;> assumption) | (apply simple_graph_algebraic_connectivity_of_card_lt_two <;> simp_all) | simpa using simple_graph_algebraic_connectivity_of_card_lt_two)
