import AFTD.Prelude

/-!
# list_is_dominant_pair

Topic: integer_programming   Node: 75d699c45fc2

Provenance: formalization of a published result. Source: arXiv:2612.44057 Sec. 1-2

A pair of rational lists (h, rho) is dominant if the partial sum of the first j entries of rho is at most the partial sum of the first j entries of h for every natural number j.
-/

/-- A pair of lists (h, rho) is dominant if every partial sum of rho is bounded by the corresponding partial sum of h. -/
def list_is_dominant_pair (h ρ : List ℚ) : Prop := ∀ j : ℕ, (ρ.take j).sum ≤ (h.take j).sum
