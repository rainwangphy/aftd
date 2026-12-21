import AFTD.Prelude

/-!
# has_neighbor_locating_coloring

Topic: graphs   Node: 8b6f82d0a351

Provenance: formalization of a published result. Source: arXiv:2612.25442:101

A simple graph G admits a neighbor-locating k-coloring if there exists a proper coloring C of G with k colors such that any two distinct vertices with the same color have different neighbor color sets.
-/

/-- A graph G has a neighbor-locating k-coloring if there exists a neighbor-locating coloring of G using at most k colors. -/
def has_neighbor_locating_coloring {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop := ∃ C : G.Coloring (Fin k), ∀ ⦃u v : V⦄, C u = C v → C '' G.neighborSet u = C '' G.neighborSet v → u = v
