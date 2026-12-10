import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphAlgebraicConnectivity

/-!
# simple_graph_algebraic_connectivity_of_card_lt_two

Topic: graphs   Node: 69940f9c62ad

Provenance: helper lemma. folklore

For any finite simple graph G on a vertex type V with fewer than two vertices, the algebraic connectivity of G is zero.
-/

/-- The algebraic connectivity of a graph on fewer than two vertices is zero. -/
theorem simple_graph_algebraic_connectivity_of_card_lt_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : Fintype.card V < 2) :
    simple_graph_algebraic_connectivity G = 0 := by
  unfold simple_graph_algebraic_connectivity
  rw [dif_neg (by omega)]
