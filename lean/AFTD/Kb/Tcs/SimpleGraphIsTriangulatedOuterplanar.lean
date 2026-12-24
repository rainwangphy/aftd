import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsOuterplanar
import AFTD.Kb.GameTheoryEconomics.IsChordal

/-!
# simple_graph_is_triangulated_outerplanar

Topic: graphs   Node: 4b5e111eaa4f

Provenance: formalization of a published result. Source: arXiv:2612.35252 Sec. 6

A simple graph G is triangulated outerplanar if it is outerplanar (contains no K₄ or K_{2,3} minor) and chordal (contains no induced cycle of length four or greater).
-/

/-- Triangulated (chordal) outerplanar graph. -/
def simple_graph_is_triangulated_outerplanar {V : Type*} (G : SimpleGraph V) : Prop := simple_graph_is_outerplanar G ∧ is_chordal G
