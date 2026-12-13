import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphBeta
import AFTD.Kb.Tcs.SimpleGraphAlgebraicConnectivity

/-!
# simple_graph_beta_eq_of_ac_eq

Topic: graphs   Node: d85979b3833b

Provenance: helper lemma. arXiv:2612.17055 Proposition 4.1

For any finite simple graph G on vertex type V and any real number τ, if the algebraic connectivity of G equals τ and the algebraic connectivity of the complement Gᶜ equals τ, then beta(G) equals τ.
-/

/-- If the algebraic connectivity of G and Gᶜ both equal τ, then beta(G) equals τ. -/
theorem simple_graph_beta_eq_of_ac_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ)
    (hG : simple_graph_algebraic_connectivity G = τ)
    (hGc : simple_graph_algebraic_connectivity Gᶜ = τ) :
    simple_graph_beta G = τ := by
  rw [simple_graph_beta, hG, hGc, max_self]
