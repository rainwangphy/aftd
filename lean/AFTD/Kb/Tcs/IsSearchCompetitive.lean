import AFTD.Prelude

/-!
# is_search_competitive

Topic: online_algorithms   Node: 468fe1299ba6

Provenance: formalization of a published result. Source: arXiv:2612.17040 Definition 2.2

A search algorithm with cost function cost is R-competitive if there exists a constant c such that for every target t with |t| ≥ 1, cost(t) ≤ R * |t| + c.
-/

/-- A search cost function on targets with |t| ≥ 1 is R-competitive if its cost is at most R * |t| + c for some constant c. -/
def is_search_competitive (cost : ℝ → ℝ) (R : ℝ) : Prop :=
  ∃ c : ℝ, ∀ t : ℝ, 1 ≤ |t| → cost t ≤ R * |t| + c
