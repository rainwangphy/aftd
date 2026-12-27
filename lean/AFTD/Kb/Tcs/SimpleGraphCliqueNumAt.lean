import AFTD.Prelude

/-!
# simple_graph_clique_num_at

Topic: graphs   Node: d8af8d74cbb9

Provenance: formalization of a published result. Source: arXiv:2612.39835, Section 1.1, line 159

For a simple graph G on a finite vertex type V and a vertex v : V, the local clique number is the natural number defined as the supremum in ℕ of the set of all natural numbers n for which there exists an n-clique s in G containing v.
-/

/-- The maximum size of a clique in a finite graph containing a given vertex. -/
noncomputable def simple_graph_clique_num_at {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := sSup {n | ∃ s, G.IsNClique n s ∧ v ∈ s}
