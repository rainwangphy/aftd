import AFTD.Prelude
import AFTD.Kb.Tcs.HasNeighborLocatingColoring

/-!
# neighbor_locating_chromatic_number

Topic: graphs   Node: 68f6e37c65ac

Provenance: formalization of a published result. Source: arXiv:2612.25442, Section 1

The neighbor-locating chromatic number of a graph G is the minimum number of colors in a neighbor-locating coloring of G.
-/

/-- The neighbor-locating chromatic number of a graph G is the minimum number of colors in a neighbor-locating coloring. -/
noncomputable def neighbor_locating_chromatic_number {V : Type*} (G : SimpleGraph V) : ℕ := sInf {k : ℕ | has_neighbor_locating_coloring G k}
