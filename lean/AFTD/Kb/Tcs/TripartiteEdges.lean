import AFTD.Prelude

/-!
# tripartite_edges

Topic: combinatorics   Node: fe3499c6156b

Provenance: formalization of a published result. Source: arXiv:2204.09666

Given a group G with decidable equality and finite subsets U₁, C, U₃ of G, tripartite_edges U₁ C U₃ is the Finset of triples (u, c, w) in U₁ ×ˢ (C ×ˢ U₃) satisfying u * c = w.
-/

/-- The edge set of the tripartite hypergraph on copies of U₁, C, and U₃ with edges (u, c, u * c). -/
def tripartite_edges {G : Type*} [Group G] [DecidableEq G] (U₁ C U₃ : Finset G) : Finset (G × G × G) :=
  (U₁ ×ˢ (C ×ˢ U₃)).filter (fun ⟨u, c, w⟩ => u * c = w)
