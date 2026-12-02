import AFTD.Prelude

/-!
# is_even_induced_subgraph

Topic: graphs   Node: 5d0b97c1398d

Provenance: formalization of a published result. Source: arXiv:2611.39564, Section 2

For a finite simple graph G on a finite vertex type V with decidable adjacency, and a finite vertex subset S : Finset V, S induces an even subgraph of G if for every vertex v ∈ S, the degree of v in the induced subgraph G[S] is even.
-/

/-- A finset S induces an even subgraph of G if every vertex in S has even degree in G[S]. -/
def is_even_induced_subgraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop := ∀ (v : V) (hv : v ∈ S), Even ((G.induce (S : Set V)).degree ⟨v, hv⟩)
