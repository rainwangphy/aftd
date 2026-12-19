import AFTD.Prelude
import AFTD.Kb.Tcs.DiscreteMixedSecondDifferenceCountIdentity

/-!
# exact_joint_counts_eq_of_cumulative_counts_eq

Topic: combinatorics   Node: 65578567ed50

Provenance: helper lemma. arXiv:2612.28892, proof of Corollary 1.2

For any finite types α and β with decidable equality and functions TL_α, TR_α : α → ℕ and TL_β, TR_β : β → ℕ: if for all l, r : ℕ the number of elements x : α satisfying l ≤ TL_α x ∧ r ≤ TR_α x equals the number of elements y : β satisfying l ≤ TL_β y ∧ r ≤ TR_β y, then for all l, r : ℕ the number of elements x : α satisfying TL_α x = l ∧ TR_α x = r equals the number of elements y : β satisfying TL_β y = l ∧ TR_β y = r.
-/

/-- Agreement of exact joint counts from agreement of cumulative counts. -/
theorem exact_joint_counts_eq_of_cumulative_counts_eq
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (TL_α TR_α : α → ℕ) (TL_β TR_β : β → ℕ)
    (h_cumul : ∀ l r, (Finset.filter (fun x : α => l ≤ TL_α x ∧ r ≤ TR_α x) Finset.univ).card =
      (Finset.filter (fun y : β => l ≤ TL_β y ∧ r ≤ TR_β y) Finset.univ).card)
    (l r : ℕ) :
    (Finset.filter (fun x : α => TL_α x = l ∧ TR_α x = r) Finset.univ).card =
      (Finset.filter (fun y : β => TL_β y = l ∧ TR_β y = r) Finset.univ).card := by
  have hα := discrete_mixed_second_difference_count_identity TL_α TR_α l r
  have hβ := discrete_mixed_second_difference_count_identity TL_β TR_β l r
  have h1 := h_cumul (l + 1) r
  have h2 := h_cumul l (r + 1)
  have h3 := h_cumul l r
  have h4 := h_cumul (l + 1) (r + 1)
  omega
