import AFTD.Prelude

/-!
# is_proper_list_coloring

Topic: graphs   Node: b0960d0c2be7

Provenance: formalization of a published result. Source: arXiv:2612.08268, Section 1

Given a simple graph G on vertex type V and a list assignment L : V → Finset C assigning a finite set of colors to each vertex, a coloring c : V → C is a proper L-coloring of G if for every vertex u : V, c u ∈ L u, and for all vertices u, w : V, if G.Adj u w then c u ≠ c w.
-/

/-- A coloring is a proper L-coloring of G if each vertex receives a color from its finite list L(u) and adjacent vertices receive distinct colors. -/
def is_proper_list_coloring {V C : Type*} (G : SimpleGraph V) (L : V → Finset C) (c : V → C) : Prop := (∀ u, c u ∈ L u) ∧ (∀ ⦃u w⦄, G.Adj u w → c u ≠ c w)
