import AFTD.Prelude

/-!
# edgeBoundary

Topic: graphs   Node: 685045ae23ff

Provenance: formalization of a published result. Source: arXiv:2612.17153, Section 4

The edge boundary of a vertex subset S in a simple graph G is the finset of undirected edges of G with one endpoint in S and the other in Sᶜ.
-/

/-- The finset of edges of G with one endpoint in S and one endpoint in Sᶜ. -/
noncomputable def edgeBoundary {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  open Classical in
  G.edgeFinset.filter (fun e => ∃ u ∈ S, ∃ v ∈ Sᶜ, e = s(u, v))
