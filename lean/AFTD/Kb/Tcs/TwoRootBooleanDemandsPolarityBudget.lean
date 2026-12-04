import AFTD.Prelude

/-!
# two_root_boolean_demands_polarity_budget

Topic: combinatorics   Node: 5475a41e4ddd

Provenance: helper lemma. Arithmetic soundness lemma for finite rooted-cut certificates in OP-2092.

If each demand is bounded by its number of satisfied Boolean literal occurrences, the sum of the demands is bounded by the sum, over variables, of the larger of that variable’s total positive and negative multiplicities.
-/

theorem two_root_boolean_demands_polarity_budget
    {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (pos neg : I → K → ℕ) (goal : I → ℕ) (value : K → Bool)
    (demand : ∀ i, goal i ≤ ∑ k, if value k then pos i k else neg i k) :
    (∑ i, goal i) ≤ ∑ k, max (∑ i, pos i k) (∑ i, neg i k) := by
  calc
    (∑ i, goal i) ≤ ∑ i, ∑ k, if value k then pos i k else neg i k :=
      Finset.sum_le_sum (fun i _ => demand i)
    _ = ∑ k, ∑ i, if value k then pos i k else neg i k := Finset.sum_comm
    _ ≤ ∑ k, max (∑ i, pos i k) (∑ i, neg i k) := by
      apply Finset.sum_le_sum
      intro k _
      cases h : value k with
      | false => simpa [h] using (Nat.le_max_right (∑ i, pos i k) (∑ i, neg i k))
      | true => simpa [h] using (Nat.le_max_left (∑ i, pos i k) (∑ i, neg i k))
