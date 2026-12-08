import AFTD.Prelude

/-!
# missing_star_core

Topic: graphs   Node: 3ccfdedeb0c5

Provenance: formalization of a published result. Source: OP-3187; arXiv:2611.34295

The missing-star core graph on Fin p with deficit r is obtained from the complete graph K_p by deleting the r edges incident to vertex 0 of the form (0, 1), ..., (0, r).
-/

/-- The complete graph K_p minus r edges incident to vertex 0. -/
def missing_star_core (p r : ℕ) : SimpleGraph (Fin p) where
  Adj u v := u ≠ v ∧ ¬ ((u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ r) ∨ (v.val = 0 ∧ 1 ≤ u.val ∧ u.val ≤ r))
