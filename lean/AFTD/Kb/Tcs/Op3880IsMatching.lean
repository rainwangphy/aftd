import AFTD.Prelude

/-!
# op3880_is_matching

Topic: combinatorics   Node: 359914b646ad

Provenance: helper lemma. step towards op3880_checkerboard_parallel_swap_optimal_all_depths

A set M of bond indices is a matching of the path on n vertices if every i ∈ M is a valid bond (1 ≤ i and i+1 ≤ n) and distinct elements are non-adjacent (i < j implies i+1 < j).
-/

/-- Predicate that a Finset of bond indices is a matching of the path on n vertices. -/
def op3880_is_matching (n : ℕ) (M : Finset ℕ) : Prop := (∀ i ∈ M, 1 ≤ i ∧ i + 1 ≤ n) ∧
  (∀ i ∈ M, ∀ j ∈ M, i < j → i + 1 < j)
