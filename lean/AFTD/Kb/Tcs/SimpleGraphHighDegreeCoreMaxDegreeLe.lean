import AFTD.Prelude

/-!
# simple_graph_high_degree_core_max_degree_le

Topic: graphs   Node: 6dc8644f5634

Provenance: formalization of a published result. Source: arXiv:2611.29111, Section 1 and Theorem 3

The induced subgraph G[V_{>= 5}(G)] on vertices of degree at least 5 in a simple graph G has maximum degree at most d.
-/

/-- The high-degree core G[V_ge_5] has maximum degree at most d. -/
def simple_graph_high_degree_core_max_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop := ∀ x : {v : V // 5 ≤ G.degree v}, (G.induce {v | 5 ≤ G.degree v}).degree x ≤ d
