import AFTD.Prelude

/-!
# bipartite_matching_is_bad_triple

Topic: combinatorics   Node: ec59003f7418

Provenance: formalization of a published result. Source: arXiv:2612.20852 Section 2

An ordered triple of graphs (X₁, X₂, X₃) on U ⊕ V is a bad triple if for every vertex u ∈ U, at least two of the three graphs share an edge incident with u.
-/

/-- An ordered triple of matchings is bad if at every vertex of U, at least two matchings share the incident edge. -/
def bipartite_matching_is_bad_triple {U V : Type*} (X₁ X₂ X₃ : SimpleGraph (U ⊕ V)) : Prop := ∀ u : U, (∃ w, X₁.Adj (Sum.inl u) w ∧ X₂.Adj (Sum.inl u) w) ∨
           (∃ w, X₁.Adj (Sum.inl u) w ∧ X₃.Adj (Sum.inl u) w) ∨
           (∃ w, X₂.Adj (Sum.inl u) w ∧ X₃.Adj (Sum.inl u) w)
