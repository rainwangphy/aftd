import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphWalkCount

/-!
# simple_graph_walk_count_eq_sum_card_walk

Topic: graphs   Node: 12c05088d3f7

Provenance: helper lemma. arXiv:2612.49979, Section 1

For any finite simple graph G and non-negative integer k, the total walk count w_k(G) equals the sum over all pairs of vertices u and v of the cardinality of the type of walks of length k from u to v in G.
-/

/-- The total walk count w_k(G) equals the sum over all vertex pairs u, v of the number of walks of length k from u to v. -/
theorem simple_graph_walk_count_eq_sum_card_walk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    simple_graph_walk_count G k = ∑ u : V, ∑ v : V, Fintype.card {p : G.Walk u v // p.length = k} := by
  dsimp [simple_graph_walk_count]
  congr 1 with u
  congr 1 with v
  exact SimpleGraph.adjMatrix_pow_apply_eq_card_walk (α := ℕ) (G := G) k u v
