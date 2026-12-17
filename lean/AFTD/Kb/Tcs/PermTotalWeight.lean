import AFTD.Prelude
import AFTD.Kb.Tcs.PermPointWeight

/-!
# perm_total_weight

Topic: combinatorics   Node: 6db3e576ab1f

Provenance: formalization of a published result. Source: arXiv:1408.2559

The total weight of all points in {0, ..., n-1} under perm_point_weight.
-/

/-- Total weight of all points in {0, ..., n-1}. -/
def perm_total_weight (n : ℕ) : ℕ := ∑ i : Fin n, perm_point_weight n i
