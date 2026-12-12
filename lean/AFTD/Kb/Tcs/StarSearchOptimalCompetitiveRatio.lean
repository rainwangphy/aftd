import AFTD.Prelude

/-!
# star_search_optimal_competitive_ratio

Topic: online_algorithms   Node: 6cfa8d8b8d31

Provenance: formalization of a published result. Source: arXiv:2612.17040 Sec. 2.2-2.3 and Sec. 5 Open Question 2

For m, k : ℕ, star_search_optimal_competitive_ratio m k is the infimum of all real R such that there exists a randomized search strategy strat : Fin (2^k) → (ℕ → ℝ × Fin m) consisting of 2^k deterministic strategies with strictly positive turn depths that visit every ray with arbitrarily large depth, and a constant c : ℝ such that for every ray r : Fin m and target distance d ≥ 1, the uniform average search cost across the 2^k strategies (where the cost of a strategy is twice the sum of depths of turns strictly preceding the first turn reaching depth at least d on ray r, plus d) is at most R * d + c.
-/

/-- The optimal competitive ratio for searching on m rays with k random bits. -/
noncomputable def star_search_optimal_competitive_ratio (m k : ℕ) : ℝ :=
  open scoped Classical in
  let isValid := fun (S : ℕ → ℝ × Fin m) =>
    (∀ n, 0 < (S n).1) ∧ (∀ (r : Fin m) (M : ℝ), ∃ n, (S n).2 = r ∧ M < (S n).1)
  let cost := fun (S : ℕ → ℝ × Fin m) (d : ℝ) (r : Fin m) =>
    let isFinding := fun i => (S i).2 = r ∧ d ≤ (S i).1 ∧ ∀ j < i, (S j).2 = r → (S j).1 < d
    if h : ∃ i, isFinding i then (2 * ∑ j ∈ Finset.range (Classical.choose h), (S j).1) + d else 0
  let isCompetitive := fun (strat : Fin (2^k) → (ℕ → ℝ × Fin m)) (R : ℝ) =>
    (∀ s, isValid (strat s)) ∧
    ∃ c : ℝ, ∀ (r : Fin m) (d : ℝ), 1 ≤ d →
      (1 / (2^k : ℝ)) * ∑ s : Fin (2^k), cost (strat s) d r ≤ R * d + c
  sInf {R : ℝ | ∃ strat, isCompetitive strat R}
