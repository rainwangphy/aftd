import AFTD.Prelude

/-!
# simple_graph_is_packing_coloring

Topic: graphs   Node: ec3b22a80cd8

Provenance: formalization of a published result. Source: arXiv:2612.28970 Section 1

For a simple graph G and sequence s of natural numbers of length k, a packing s-coloring is a coloring c : V → Fin k such that any two distinct vertices u, v with c u = c v satisfy s(c u) < G.edist u v.
-/

/-- A packing s-coloring assigns colors such that same-color vertices have distance greater than s(c(u)). -/
def simple_graph_is_packing_coloring {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (s : Fin k → ℕ) (c : V → Fin k) : Prop := ∀ ⦃u v : V⦄, c u = c v → u ≠ v → (s (c u) : ℕ∞) < G.edist u v
