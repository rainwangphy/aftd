import AFTD.Prelude
import AFTD.Kb.Tcs.PermFixedPointsWeight
import AFTD.Kb.Tcs.PermTotalWeight

/-!
# perm_weighted_majority_family

Topic: combinatorics   Node: 901a8332e9bb

Provenance: formalization of a published result. Source: arXiv:1408.2559

For a natural number n, perm_weighted_majority_family n is the Finset of permutations σ of Fin n filtered from Finset.univ by the condition that perm_total_weight n < 2 * perm_fixed_points_weight σ.
-/

/-- The Finset of permutations in S_n whose fixed points have total weight strictly greater than half the total weight. -/
def perm_weighted_majority_family (n : ℕ) : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ => perm_total_weight n < 2 * perm_fixed_points_weight σ
