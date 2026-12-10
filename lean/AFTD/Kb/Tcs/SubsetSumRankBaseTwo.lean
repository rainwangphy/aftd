import AFTD.Prelude
import AFTD.Kb.Tcs.BaseSubsetSumRank
import AFTD.Kb.Tcs.SubsetSumRank
import AFTD.Kb.Tcs.BaseSubsetSumRankLe
import AFTD.Kb.Tcs.BaseProgression

/-!
# subset_sum_rank_base_two

Topic: combinatorics   Node: 1bef6ef2edd1

Provenance: helper lemma. arXiv:2612.10695, "Ordered Linear Dependence and Subset-Sum Rank", Section 1

The subset-sum rank of the base progression for N = 2 equals 2.
-/

lemma subset_sum_rank_base_two_ge_of_forall_representing
    (P : Finset ℝ) (k : ℕ)
    (h : ∀ A : Finset ℝ, (∀ p ∈ P, ∃ s ⊆ A, ∑ x ∈ s, x = p) → k ≤ A.card) :
    k ≤ subset_sum_rank P := by
  unfold subset_sum_rank
  apply le_csInf
  · refine ⟨P.card, P, rfl, fun p hp => ⟨{p}, Finset.singleton_subset_iff.mpr hp, Finset.sum_singleton id p⟩⟩
  · rintro n ⟨A, rfl, hA⟩
    exact h A hA

lemma subset_sum_rank_base_two_mem_base_progression_one : (1 : ℝ) ∈ base_progression 2 := by
  unfold base_progression
  rw [Finset.mem_image]
  refine ⟨0, by simp, by simp⟩

lemma subset_sum_rank_base_two_mem_base_progression_two : (2 : ℝ) ∈ base_progression 2 := by
  unfold base_progression
  rw [Finset.mem_image]
  refine ⟨1, by simp, by simp⟩

lemma subset_sum_rank_base_two_mem_of_sum_singleton (A : Finset ℝ) (hA : A.card ≤ 1) (p : ℝ) (hp : p ≠ 0)
    (s : Finset ℝ) (hs : s ⊆ A) (hsum : ∑ x ∈ s, x = p) : p ∈ A := by
  have hscard : s.card ≤ 1 := (Finset.card_le_card hs).trans hA
  have hsne : s ≠ ∅ := by
    rintro rfl
    simp at hsum
    exact hp hsum.symm
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hscard (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hsne)))
  rw [Finset.sum_singleton] at hsum
  subst hsum
  exact hs (Finset.mem_singleton_self x)

/-- The subset-sum rank of the base progression for N = 2 equals 2. -/
theorem subset_sum_rank_base_two : base_subset_sum_rank 2 = 2 := by
  have hle : base_subset_sum_rank 2 ≤ 2 := base_subset_sum_rank_le 2 (by norm_num)
  have hge : 2 ≤ base_subset_sum_rank 2 := by
    unfold base_subset_sum_rank
    apply subset_sum_rank_base_two_ge_of_forall_representing
    intro A hA
    by_contra! hcard
    have hA1 : A.card ≤ 1 := by omega
    obtain ⟨s1, hs1, hsum1⟩ := hA 1 subset_sum_rank_base_two_mem_base_progression_one
    have h1 : (1 : ℝ) ∈ A := subset_sum_rank_base_two_mem_of_sum_singleton A hA1 1 (by norm_num) s1 hs1 hsum1
    obtain ⟨s2, hs2, hsum2⟩ := hA 2 subset_sum_rank_base_two_mem_base_progression_two
    have h2 : (2 : ℝ) ∈ A := subset_sum_rank_base_two_mem_of_sum_singleton A hA1 2 (by norm_num) s2 hs2 hsum2
    have hsub : {(1 : ℝ), (2 : ℝ)} ⊆ A := by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨h1, h2⟩
    have h2le : ({1, 2} : Finset ℝ).card ≤ A.card := Finset.card_le_card hsub
    have hcard2 : ({1, 2} : Finset ℝ).card = 2 := Finset.card_pair_eq_two_iff.mpr (by norm_num)
    omega
  exact le_antisymm hle hge
