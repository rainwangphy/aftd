import AFTD.Prelude

/-!
# randomized_bidding_grid_cover

Topic: online_algorithms   Node: c6c02901bed3

Provenance: helper lemma. step towards randomized_online_bidding_sharp_gap

The grid cover value of a grid d on the indices 0, …, n: the supremum of all lam ≥ 0 for which there is a nonnegative matrix μ on pairs i < j ≤ n whose row capacity ∑_{j ∈ (i, n]} d j * μ i j is at most the increment d (i+1) − d i, and whose mass across every cut k ∈ {1, …, n} (the pairs i < k ≤ j) is at least lam.
-/

/-- Grid cover value of a finite grid: the finite dual program associated with randomized_bidding_dual_value. -/
noncomputable def randomized_bidding_grid_cover (n : ℕ) (d : ℕ → ℝ) : ℝ := sSup {lam : ℝ | 0 ≤ lam ∧ ∃ μ : ℕ → ℕ → ℝ,
    (∀ i j, 0 ≤ μ i j) ∧
    (∀ i, i < n → ∑ j ∈ Finset.Icc (i + 1) n, d j * μ i j ≤ d (i + 1) - d i) ∧
    (∀ k, 1 ≤ k → k ≤ n → lam ≤ ∑ i ∈ Finset.range k, ∑ j ∈ Finset.Icc k n, μ i j)}
