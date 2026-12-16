import AFTD.Prelude

/-!
# edgeCut

Topic: combinatorics   Node: 7a279753b63f

Provenance: formalization of a published result. Source: scout/2612-21463-extremal-facet-counts-for-symmetric-edge-polytopes.md:367

The edge cut δ(A) in a simple graph G is the set of edges of G having one endpoint in A and the other in the complement of A.
-/

/-- The cut δ(A) in a simple graph G determined by a vertex subset A. -/
def edgeCut {V : Type*} (G : SimpleGraph V) (A : Set V) : Set (Sym2 V) := (G.between A Aᶜ).edgeSet
