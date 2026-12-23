import AFTD.Prelude

/-!
# graph_is_grundy_coloring

Topic: graphs   Node: 86bc9529ae82

Provenance: formalization of a published result. Source: arXiv:2612.32930:110

A proper coloring c of a simple graph G using colors in Fin k is a Grundy coloring if c is surjective and every vertex v has a neighbor of color j for every color j strictly less than c(v).
-/

/-- A proper k-coloring of a simple graph is a Grundy coloring if each vertex has a neighbor in every color class smaller than its own. -/
def graph_is_grundy_coloring {V : Type*} (G : SimpleGraph V) {k : ℕ} (c : G.Coloring (Fin k)) : Prop := Function.Surjective c ∧ ∀ (v : V) (j : Fin k), j < c v → ∃ u : V, G.Adj v u ∧ c u = j
