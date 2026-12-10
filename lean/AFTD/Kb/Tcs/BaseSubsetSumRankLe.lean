import AFTD.Prelude
import AFTD.Kb.Tcs.BaseSubsetSumRank
import AFTD.Kb.Tcs.BaseProgression

/-!
# base_subset_sum_rank_le

Topic: combinatorics   Node: b2f851672e24

Provenance: helper lemma. arXiv:2612.10695, "Ordered Linear Dependence and Subset-Sum Rank", Section 1

For every natural number N ≥ 2, the subset-sum rank of the base progression of length N is at most N.
-/

/-- The subset-sum rank of the base progression of length N is at most N. -/
theorem base_subset_sum_rank_le (N : ℕ) (hN : 2 ≤ N) : base_subset_sum_rank N ≤ N := by
  have _ := hN
  have hmem : (base_progression N).card ∈ { n : ℕ | ∃ A : Finset ℝ, A.card = n ∧ ∀ p ∈ base_progression N, ∃ s ⊆ A, ∑ x ∈ s, x = p } :=
    ⟨base_progression N, rfl, fun p hp => ⟨{p}, Finset.singleton_subset_iff.mpr hp, Finset.sum_singleton id p⟩⟩
  have hrank : base_subset_sum_rank N ≤ (base_progression N).card := Nat.sInf_le hmem
  have hcard : (base_progression N).card ≤ N := by
    unfold base_progression
    exact (Finset.card_image_le (s := Finset.range N)).trans (by simp)
  exact hrank.trans hcard
