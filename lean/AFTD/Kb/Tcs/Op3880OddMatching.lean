import AFTD.Prelude

/-!
# op3880_odd_matching

Topic: combinatorics   Node: 4988fedbf136

Provenance: helper lemma. step towards op3880_checkerboard_parallel_swap_optimal_all_depths

The set of all odd bond indices among 1,...,n-1.
-/

/-- The full odd matching of the path on n vertices. -/
def op3880_odd_matching (n : ℕ) : Finset ℕ := (Finset.range n).filter (fun i => 1 ≤ i ∧ i % 2 = 1)
