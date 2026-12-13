import AFTD.Prelude

/-!
# split_system_card_le_one_of_dist_gt_half

Topic: combinatorics   Node: afde2246f62f

Provenance: helper lemma. arXiv:2612.01710 Sec. 2

For any natural number n and any family P of subsets of Fin n, if every pair of distinct sets A, B ∈ P satisfies n < 2 * min (|A ∆ B|, |A ∆ Bᶜ|), then the cardinality of P is at most 1.
-/

open scoped symmDiff in
/-- Any split family on Fin n with pairwise split distance strictly greater than n/2 has cardinality at most 1. -/
theorem split_system_card_le_one_of_dist_gt_half {n : ℕ} (P : Finset (Finset (Fin n)))
    (hP : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → n < 2 * min (A ∆ B).card (A ∆ Bᶜ).card) :
    P.card ≤ 1 := by
  by_contra h
  have h_gt : 1 < P.card := by omega
  rcases Finset.one_lt_card.mp h_gt with ⟨A, hA, B, hB, hne⟩
  have h_lt := hP A hA B hB hne
  have h_compl : A ∆ Bᶜ = (A ∆ B)ᶜ := by
    ext x
    simp [symmDiff]
    tauto
  have h_sum : (A ∆ B).card + (A ∆ Bᶜ).card = n := by
    rw [h_compl, add_comm, Finset.card_compl_add_card, Fintype.card_fin]
  have h_le : 2 * min (A ∆ B).card (A ∆ Bᶜ).card ≤ (A ∆ B).card + (A ∆ Bᶜ).card := by
    omega
  omega
