import AFTD.Prelude
import AFTD.Kb.Tcs.HasLocatingColoring

/-!
# locating_chromatic_number

Topic: graphs   Node: c72b7f079d7e

Provenance: formalization of a published result. Source: arXiv:2612.25442, Section 1

The locating chromatic number of a graph G is the minimum number of colors in a locating coloring of G.
-/

/-- The locating chromatic number of a graph G is the minimum number of colors in a locating coloring. -/
noncomputable def locating_chromatic_number {V : Type*} (G : SimpleGraph V) : ℕ := sInf {k : ℕ | has_locating_coloring G k}
