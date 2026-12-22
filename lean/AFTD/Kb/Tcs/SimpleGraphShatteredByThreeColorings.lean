import AFTD.Prelude

/-!
# simple_graph_shattered_by_three_colorings

Topic: graphs   Node: 043bb4a54c22

Provenance: formalization of a published result. Source: arXiv:2612.30951, '3-Colorability of Graphs of Diameter 2 in Quasi-Polynomial Time via PAC List Learning', Section 2.1

A subset of vertices X of a simple graph G is shattered by the proper 3-colorings of G if every coloring b : X → Fin 3 extends to a proper 3-coloring c : G.Coloring (Fin 3) agreeing with b on X.
-/

/-- A subset of vertices in a simple graph is shattered by its proper 3-colorings if every 3-coloring of the subset extends to a proper 3-coloring of the graph. -/
def simple_graph_shattered_by_three_colorings {V : Type*} (G : SimpleGraph V) (X : Set V) : Prop := ∀ b : X → Fin 3, ∃ c : G.Coloring (Fin 3), ∀ x : X, c x = b x
