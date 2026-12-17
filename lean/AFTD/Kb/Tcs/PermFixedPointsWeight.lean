import AFTD.Prelude
import AFTD.Kb.Tcs.PermPointWeight

/-!
# perm_fixed_points_weight

Topic: combinatorics   Node: cc35e3ccd2de

Provenance: formalization of a published result. Source: arXiv:1408.2559

The total weight of the fixed points of a permutation σ is the sum of perm_point_weight n i over all i with σ(i) = i.
-/

/-- Total weight of the fixed points of a permutation σ in S_n. -/
def perm_fixed_points_weight {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := ∑ i : Fin n, if σ i = i then perm_point_weight n i else 0
