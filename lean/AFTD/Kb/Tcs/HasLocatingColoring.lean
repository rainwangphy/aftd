import AFTD.Prelude
import AFTD.Kb.Tcs.IsLocatingColoring

/-!
# has_locating_coloring

Topic: graphs   Node: 6743eaed8660

Provenance: formalization of a published result. Source: arXiv:2612.25442, Section 1

A graph G admits a locating k-coloring if there exists a locating coloring of G using k colors.
-/

/-- A graph G has a locating k-coloring if there exists a locating coloring with k colors. -/
def has_locating_coloring {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop := ∃ C : G.Coloring (Fin k), is_locating_coloring G C
