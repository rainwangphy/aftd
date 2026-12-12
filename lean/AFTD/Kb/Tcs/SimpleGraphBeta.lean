import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphAlgebraicConnectivity

/-!
# simple_graph_beta

Topic: graphs   Node: d8f1449551ff

Provenance: formalization of a published result. Source: arXiv:2612.17055 Section 1

For any finite simple graph G on a vertex type V, beta(G) is the maximum of the algebraic connectivity of G and the algebraic connectivity of the complement of G.
-/

/-- The maximum complementary algebraic connectivity beta(G) = max(lambda_2(G), lambda_2(Gᶜ)). -/
noncomputable def simple_graph_beta {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ := max (simple_graph_algebraic_connectivity G) (simple_graph_algebraic_connectivity Gᶜ)
