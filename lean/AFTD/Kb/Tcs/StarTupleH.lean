import AFTD.Prelude

/-!
# star_tuple_h

Topic: combinatorics   Node: 0a0abf31e8c4

Provenance: formalization of a published result. Source: arXiv:2612.04750, Section 2

For a tuple of stars with leaf counts t_i for i in Fin p, star_tuple_h t is the number of indices i such that d_i = t_i - 1 is odd.
-/

/-- The number of stars with odd degree capacity d_i = t_i - 1 in a star tuple. -/
def star_tuple_h {p : ℕ} (t : Fin p → ℕ) : ℕ := ((Finset.univ : Finset (Fin p)).filter (fun i => (t i - 1) % 2 = 1)).card
