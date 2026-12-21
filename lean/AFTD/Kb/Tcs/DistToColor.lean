import AFTD.Prelude

/-!
# dist_to_color

Topic: graphs   Node: 99f4a08ab1f7

Provenance: formalization of a published result. Source: arXiv:2612.25442, Section 1

The distance from a vertex u in a graph G to a color class c under a coloring C is the infimum of the graph distances from u to vertices of color c.
-/

/-- Distance from a vertex u to the color class of color c under coloring C. -/
noncomputable def dist_to_color {V α : Type*} (G : SimpleGraph V) (C : G.Coloring α) (u : V) (c : α) : ℕ := sInf {d : ℕ | ∃ w, C w = c ∧ G.dist u w = d}
