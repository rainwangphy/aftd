import AFTD.Prelude

/-!
# IsListKrColorable

Topic: graphs   Node: f1da9c65e383

Provenance: formalization of a published result. Source: arXiv:2612.04413 Sec. 1

A graph G is list (r, q)-colorable if for every assignment of color lists of size at least q to its vertices, there is a choice of color from each list such that no clique of size r is monochromatic.
-/

/-- A graph is list (r, q)-colorable if any list assignment of size q admits a coloring with no monochromatic K_r. -/
def IsListKrColorable {V : Type*} (G : SimpleGraph V) (r : ℕ) (q : ℕ) : Prop := ∀ L : V → Finset ℕ, (∀ v, q ≤ (L v).card) →
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ a : ℕ, G.CliqueFreeOn {v | c v = a} r
