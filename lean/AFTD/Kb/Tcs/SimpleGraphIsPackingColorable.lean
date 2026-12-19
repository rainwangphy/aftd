import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsPackingColoring

/-!
# simple_graph_is_packing_colorable

Topic: graphs   Node: fab74bf69620

Provenance: formalization of a published result. Source: arXiv:2612.28970 Section 1

A simple graph G is packing s-colorable for a sequence s : Fin k → ℕ if there exists a packing s-coloring c : V → Fin k of G.
-/

/-- A simple graph is packing s-colorable if there exists a packing s-coloring. -/
def simple_graph_is_packing_colorable {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (s : Fin k → ℕ) : Prop := ∃ c : V → Fin k, simple_graph_is_packing_coloring G s c
