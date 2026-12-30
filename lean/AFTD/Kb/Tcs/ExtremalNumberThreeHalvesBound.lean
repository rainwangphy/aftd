import AFTD.Prelude

/-!
# extremal_number_three_halves_bound

Topic: graphs   Node: 0cf33461dbc9

Provenance: formalization of a published result. Source: arXiv:2612.43846, Conjecture 1

A graph H satisfies the extremal three-halves bound if its extremal number satisfies ex(n, H) ≤ C n^(3/2) for some constant C > 0 and all n.
-/

/-- The extremal number of a graph H satisfies ex(n, H) = O(n^(3/2)). -/
def extremal_number_three_halves_bound {W : Type*} (H : SimpleGraph W) : Prop := ∃ C > 0, ∀ n : ℕ, (SimpleGraph.extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ)
