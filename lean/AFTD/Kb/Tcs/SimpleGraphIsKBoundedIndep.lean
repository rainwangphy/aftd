import AFTD.Prelude

/-!
# simple_graph_is_k_bounded_indep

Topic: graphs   Node: 92ddc5a45b44

Provenance: formalization of a published result. Source: arXiv:2612.41282, Section 1

A vertex subset S of a finite simple graph G is k-independent if every vertex in S has at most k neighbors in S.
-/

/-- A vertex set induces a subgraph with maximum degree at most k. -/
def simple_graph_is_k_bounded_indep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) : Prop := ∀ v ∈ S, (G.neighborFinset v ∩ S).card ≤ k
