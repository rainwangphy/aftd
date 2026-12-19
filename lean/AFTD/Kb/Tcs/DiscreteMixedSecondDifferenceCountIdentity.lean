import AFTD.Prelude

/-!
# discrete_mixed_second_difference_count_identity

Topic: combinatorics   Node: cffe672795bb

Provenance: helper lemma. arXiv:2612.28892, proof of Corollary 1.2

For any finite type α with decidable equality, any two functions TL, TR : α → ℕ, and any natural numbers l, r : ℕ: the number of elements x : α satisfying TL x = l ∧ TR x = r plus the number of elements satisfying l + 1 ≤ TL x ∧ r ≤ TR x plus the number of elements satisfying l ≤ TL x ∧ r + 1 ≤ TR x equals the number of elements satisfying l ≤ TL x ∧ r ≤ TR x plus the number of elements satisfying l + 1 ≤ TL x ∧ r + 1 ≤ TR x.
-/

/-- Discrete mixed second difference identity for exact counts from cumulative counts on a finite type. -/
theorem discrete_mixed_second_difference_count_identity
    {α : Type*} [Fintype α] [DecidableEq α] (TL TR : α → ℕ) (l r : ℕ) :
    (Finset.filter (fun x : α => TL x = l ∧ TR x = r) Finset.univ).card +
      (Finset.filter (fun x : α => l + 1 ≤ TL x ∧ r ≤ TR x) Finset.univ).card +
      (Finset.filter (fun x : α => l ≤ TL x ∧ r + 1 ≤ TR x) Finset.univ).card =
    (Finset.filter (fun x : α => l ≤ TL x ∧ r ≤ TR x) Finset.univ).card +
      (Finset.filter (fun x : α => l + 1 ≤ TL x ∧ r + 1 ≤ TR x) Finset.univ).card := by
  simp_rw [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> omega
