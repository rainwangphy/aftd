import AFTD.Prelude

/-!
# simple_graph_is_r_choosable

Topic: graphs   Node: aa920e1d68fb

Provenance: formalization of a published result. Source: arXiv:2612.04413 Sec. 1, line 110

A graph G is (q, r)-choosable if for every assignment of color lists of size q to its vertices, there is a coloring choosing from each list such that no r-clique in G is monochromatic.
-/

/-- Predicate that a graph admits an r-clique-free coloring from any lists of size q. -/
def simple_graph_is_r_choosable {V : Type*} (G : SimpleGraph V) (q r : ℕ) : Prop := ∀ L : V → Finset ℕ, (∀ v, (L v).card = q) →
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧
      ∀ s : Finset V, G.IsNClique r s → ¬ ∀ u ∈ s, ∀ v ∈ s, c u = c v
