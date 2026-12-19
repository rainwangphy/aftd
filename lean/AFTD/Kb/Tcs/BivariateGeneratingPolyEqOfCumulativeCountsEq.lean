import AFTD.Prelude
import AFTD.Kb.Tcs.ExactJointCountsEqOfCumulativeCountsEq

/-!
# bivariate_generating_poly_eq_of_cumulative_counts_eq

Topic: combinatorics   Node: 7a92f0c2df51

Provenance: formalization of a published result. Source: arXiv:2612.28892 Corollary 1.2 -- ASMs and ASTs with prescribed zero boundaries

For any finite types α and β with decidable equality, n : ℕ, and functions TL_α, TR_α : α → ℕ and TL_β, TR_β : β → ℕ strictly bounded by n: if for all l, r < n the number of elements x : α satisfying l ≤ TL_α x ∧ r ≤ TR_α x equals the number of elements y : β satisfying l ≤ TL_β y ∧ r ≤ TR_β y, then for any commutative semiring R and any u, v : R, the sum over all x : α of u ^ (TL_α x) * v ^ (TR_α x) equals the sum over all y : β of u ^ (TL_β y) * v ^ (TR_β y).
-/

lemma bivariate_generating_poly_eq_of_cumulative_counts_eq_filter_empty
    {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ)
    (TL_α TR_α : α → ℕ) (h_bound_α : ∀ x : α, TL_α x < n ∧ TR_α x < n) (l r : ℕ)
    (h : ¬ (l < n ∧ r < n)) :
    (Finset.filter (fun x : α => l ≤ TL_α x ∧ r ≤ TR_α x) Finset.univ) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro x _ ⟨hl, hr⟩
  obtain ⟨h1, h2⟩ := h_bound_α x
  omega

lemma bivariate_generating_poly_eq_of_cumulative_counts_eq_sum_fiberwise
    {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (TL_α TR_α : α → ℕ)
    (h_bound_α : ∀ x : α, TL_α x < n ∧ TR_α x < n)
    {R : Type*} [CommSemiring R] (u v : R) :
    Finset.sum Finset.univ (fun x : α => u ^ (TL_α x) * v ^ (TR_α x)) =
    Finset.sum (Finset.range n ×ˢ Finset.range n)
      (fun p => (Finset.filter (fun x : α => TL_α x = p.1 ∧ TR_α x = p.2) Finset.univ).card • (u ^ p.1 * v ^ p.2)) := by
  have h_maps : ∀ x ∈ (Finset.univ : Finset α), (TL_α x, TR_α x) ∈ Finset.range n ×ˢ Finset.range n := by
    intro x _
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact h_bound_α x
  rw [← Finset.sum_fiberwise_of_maps_to h_maps]
  apply Finset.sum_congr rfl
  intro p _
  have h_const : ∀ x ∈ Finset.filter (fun x : α => (TL_α x, TR_α x) = p) Finset.univ,
      u ^ TL_α x * v ^ TR_α x = u ^ p.1 * v ^ p.2 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨_, hp⟩ := hx
    have h1 : TL_α x = p.1 := congrArg Prod.fst hp
    have h2 : TR_α x = p.2 := congrArg Prod.snd hp
    rw [h1, h2]
  rw [Finset.sum_congr rfl h_const]
  rw [Finset.sum_const]
  congr 2
  ext x
  simp [Prod.ext_iff]

/-- Corollary 1.2: Joint distribution of maximal boundary sizes for array families of order n from equal cumulative counts. -/
theorem bivariate_generating_poly_eq_of_cumulative_counts_eq
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (n : ℕ) (TL_α TR_α : α → ℕ) (TL_β TR_β : β → ℕ)
    (h_bound_α : ∀ x : α, TL_α x < n ∧ TR_α x < n)
    (h_bound_β : ∀ y : β, TL_β y < n ∧ TR_β y < n)
    (h_cumul : ∀ l r, l < n → r < n →
      (Finset.filter (fun x : α => l ≤ TL_α x ∧ r ≤ TR_α x) Finset.univ).card =
      (Finset.filter (fun y : β => l ≤ TL_β y ∧ r ≤ TR_β y) Finset.univ).card)
    {R : Type*} [CommSemiring R] (u v : R) :
    Finset.sum Finset.univ (fun x : α => u ^ (TL_α x) * v ^ (TR_α x)) =
      Finset.sum Finset.univ (fun y : β => u ^ (TL_β y) * v ^ (TR_β y)) := by
  have h_cumul_all : ∀ l r,
      (Finset.filter (fun x : α => l ≤ TL_α x ∧ r ≤ TR_α x) Finset.univ).card =
      (Finset.filter (fun y : β => l ≤ TL_β y ∧ r ≤ TR_β y) Finset.univ).card := by
    intro l r
    by_cases h : l < n ∧ r < n
    · exact h_cumul l r h.1 h.2
    · rw [bivariate_generating_poly_eq_of_cumulative_counts_eq_filter_empty n TL_α TR_α h_bound_α l r h,
          bivariate_generating_poly_eq_of_cumulative_counts_eq_filter_empty n TL_β TR_β h_bound_β l r h]
      rfl
  have h_exact : ∀ l r,
      (Finset.filter (fun x : α => TL_α x = l ∧ TR_α x = r) Finset.univ).card =
      (Finset.filter (fun y : β => TL_β y = l ∧ TR_β y = r) Finset.univ).card :=
    exact_joint_counts_eq_of_cumulative_counts_eq TL_α TR_α TL_β TR_β h_cumul_all
  rw [bivariate_generating_poly_eq_of_cumulative_counts_eq_sum_fiberwise n TL_α TR_α h_bound_α u v]
  rw [bivariate_generating_poly_eq_of_cumulative_counts_eq_sum_fiberwise n TL_β TR_β h_bound_β u v]
  apply Finset.sum_congr rfl
  intro p _
  rw [h_exact p.1 p.2]
