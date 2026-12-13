import AFTD.Prelude
import AFTD.Kb.Tcs.GraphCompatibilityGraph

/-!
# graph_strong_chromatic_index

Topic: graphs   Node: f1294d525f81

Provenance: formalization of a published result. Source: arXiv:2612.09046 Section 1, p. 2

The strong chromatic index of a simple graph G is the chromatic number of the complement of its compatibility graph, representing the minimum number of induced matchings partitioning the edge set of G.
-/

/-- The strong chromatic index of a simple graph G, defined as the chromatic number of the complement of its compatibility graph. -/
noncomputable def graph_strong_chromatic_index {V : Type*} (G : SimpleGraph V) : ℕ∞ := (graph_compatibility_graph G)ᶜ.chromaticNumber
