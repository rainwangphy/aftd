import AFTD.Prelude

/-!
# star_tuple_S

Topic: combinatorics   Node: df46d2e6564a

Provenance: formalization of a published result. Source: arXiv:2612.04750, Section 2

For a tuple of stars with leaf counts t_i for i in Fin p, star_tuple_S t is the sum over all i of d_i = t_i - 1.
-/

/-- The sum of degree capacities d_i = t_i - 1 for a tuple of stars. -/
def star_tuple_S {p : ℕ} (t : Fin p → ℕ) : ℕ := ∑ i : Fin p, (t i - 1)
