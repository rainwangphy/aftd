import AFTD.Prelude

/-!
# is_clique_saturated

Topic: graphs   Node: f4007b37a1da

Provenance: formalization of a published result. Source: scout/2612-42908-on-four-problems-concerning-generalized-saturation-numbers.md:140

A simple graph G is K_s-saturated if it contains no clique of size s, but adding any missing edge creates an s-clique.
-/

/-- A simple graph G is K_s-saturated if G is K_s-free but adding any nonedge creates a K_s. -/
def is_clique_saturated {V : Type*} (G : SimpleGraph V) (s : ℕ) : Prop :=
  G.CliqueFree s ∧ ∀ u v : V, u ≠ v → ¬ G.Adj u v → ¬ (G ⊔ SimpleGraph.edge u v).CliqueFree s
