import AFTD.Prelude
import AFTD.Kb.Tcs.PermWeightedMajorityFamily
import AFTD.Kb.Tcs.PermPointWeight
import AFTD.Kb.Tcs.PermFixedPointsWeight
import AFTD.Kb.Tcs.PermTotalWeight

/-!
# perm_weighted_majority_family_intersecting

Topic: combinatorics   Node: fea2a73233ea

Provenance: helper lemma. arXiv:1408.2559

For any natural number n and any permutations σ, τ in perm_weighted_majority_family n, there exists an index i : Fin n such that σ(i) = τ(i).
-/

/-- Any two permutations in the weighted majority family have a common fixed point and thus intersect. -/
theorem perm_weighted_majority_family_intersecting (n : ℕ) (σ τ : Equiv.Perm (Fin n)) (hσ : σ ∈ perm_weighted_majority_family n) (hτ : τ ∈ perm_weighted_majority_family n) : ∃ i : Fin n, σ i = τ i := by
  simp only [perm_weighted_majority_family, Finset.mem_filter, Finset.mem_univ, true_and] at hσ hτ
  by_contra h
  push Not at h
  have hpoint : ∀ i : Fin n,
      (if σ i = i then perm_point_weight n i else 0) +
      (if τ i = i then perm_point_weight n i else 0) ≤ perm_point_weight n i := by
    intro i
    have hne : σ i ≠ τ i := h i
    by_cases hs : σ i = i
    · have ht : τ i ≠ i := by
        intro ht'
        exact hne (by rw [hs, ht'])
      simp [hs, ht]
    · by_cases ht : τ i = i <;> simp [hs, ht]
  have hsum : perm_fixed_points_weight σ + perm_fixed_points_weight τ ≤ perm_total_weight n := by
    unfold perm_fixed_points_weight perm_total_weight
    calc
      (∑ i, (if σ i = i then perm_point_weight n i else 0)) +
          (∑ i, (if τ i = i then perm_point_weight n i else 0))
          = ∑ i, ((if σ i = i then perm_point_weight n i else 0) +
              (if τ i = i then perm_point_weight n i else 0)) := by
            rw [Finset.sum_add_distrib]
      _ ≤ ∑ i, perm_point_weight n i := Finset.sum_le_sum (fun i _ => hpoint i)
  unfold perm_fixed_points_weight perm_total_weight at hσ hτ hsum
  omega
