import AFTD.Prelude

/-!
# finite_load_excess_bound

Topic: graphs   Node: 534c69c21985

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

Assign a finite set R of natural-number indices to a finite set Q by a. Each natural size k(r) is at least a threshold h and at most c(a(r)). If the total size in each q is at most m(q), the sum of k(r)−h over R is at most the sum of max(c(q)−h, m(q)−2h) over Q, using natural subtraction.
-/

theorem finite_load_excess_bound (R Q : Finset ℕ) (a k m c : ℕ → ℕ) (h : ℕ)
    (dest : ∀ r ∈ R, a r ∈ Q)
    (size : ∀ r ∈ R, h ≤ k r ∧ k r ≤ c (a r))
    (load : ∀ q ∈ Q, (∑ r ∈ R with a r = q, k r) ≤ m q) :
    (∑ r ∈ R, (k r - h)) ≤ ∑ q ∈ Q, max (c q - h) (m q - 2*h) := by
  rw [← Finset.sum_fiberwise_of_maps_to dest (fun r => k r - h)]
  apply Finset.sum_le_sum
  intro q hq
  let F := R.filter fun r => a r = q
  have hload : ∑ r ∈ F, k r ≤ m q := load q hq
  have hf (r : ℕ) (hr : r ∈ F) : h ≤ k r ∧ k r ≤ c q := by
    obtain ⟨hR, he⟩ := Finset.mem_filter.mp hr
    exact he ▸ size r hR
  by_cases h2 : 2 ≤ F.card
  · have hsum : (∑ r ∈ F, (k r - h)) + F.card*h = ∑ r ∈ F, k r := by
      have hc : F.card*h = ∑ _r ∈ F, h := by simp
      rw [hc,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r hr => Nat.sub_add_cancel (hf r hr).1
    change (∑ r ∈ F, (k r - h)) ≤ _
    exact le_trans (by have hm := Nat.mul_le_mul_right h h2; omega :
      (∑ r ∈ F, (k r - h)) ≤ m q - 2*h) (le_max_right _ _)
  have hc : (∑ r ∈ F, (k r - h)) ≤ ∑ _r ∈ F, (c q - h) := by
    exact Finset.sum_le_sum fun r hr => Nat.sub_le_sub_right (hf r hr).2 h
  rw [Finset.sum_const, smul_eq_mul] at hc
  exact le_trans (hc.trans (le_trans (Nat.mul_le_mul_right _ (show F.card ≤ 1 by omega))
    (le_of_eq (one_mul _)))) (le_max_left _ _)
