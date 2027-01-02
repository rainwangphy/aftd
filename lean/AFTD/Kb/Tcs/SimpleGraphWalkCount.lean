import AFTD.Prelude

/-!
# simple_graph_walk_count

Topic: graphs   Node: 8a5d135cc753

Provenance: formalization of a published result. Source: arXiv:2612.49979, Section 1

Let G be a finite simple graph and k a non-negative integer. The total walk count w_k(G) is the sum over all vertex pairs (u, v) of the (u, v)-entry of the k-th power of the adjacency matrix of G.
-/

/-- The total number of walks of length k in a finite simple graph G, defined as the sum of all entries of the k-th power of its adjacency matrix. -/
def simple_graph_walk_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ := ∑ u : V, ∑ v : V, (G.adjMatrix ℕ ^ k) u v
