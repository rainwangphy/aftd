import AFTD.Prelude

/-!
# bipartite_reversed_edges

Topic: combinatorics   Node: 3459e7148b8a

Provenance: formalization of a published result. Source: arXiv:2612.49318, Section 3

Given a finite type V with decidable equality, a simple graph G on V with decidable adjacency, two subsets A, B : Set V, and a linear order L on V, bipartite_reversed_edges G A B L is the Finset (Sym2 V) of edges e in G.edgeFinset for which there exist a in A and b in B such that e = s(a, b) and L.lt b a.
-/

/-- The Finset of edges in G.edgeFinset with one endpoint in A and one in B reversed by L. -/
noncomputable def bipartite_reversed_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Set V) (L : LinearOrder V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e => ∃ a ∈ A, ∃ b ∈ B, e = s(a, b) ∧ L.lt b a)
