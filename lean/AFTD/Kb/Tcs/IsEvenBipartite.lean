import AFTD.Prelude

/-!
# is_even_bipartite

Topic: graphs   Node: 20f334ff8707

Provenance: formalization of a published result. Source: arXiv:2612.42630 Section 2

A simple graph G on a finite vertex set V is even-bipartite if its vertex set can be partitioned into two disjoint subsets A and B with union equal to all of V, each having even cardinality, such that G is bipartite with parts A and B.
-/

/-- A simple graph on a finite vertex set is even-bipartite if its vertices partition into two disjoint parts of even cardinality with no internal edges. -/
def is_even_bipartite {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := ∃ A B : Set V, Disjoint A B ∧ A ∪ B = Set.univ ∧ G.IsBipartiteWith A B ∧ Even A.ncard ∧ Even B.ncard
