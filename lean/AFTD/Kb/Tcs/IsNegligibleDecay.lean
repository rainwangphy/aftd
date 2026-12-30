import AFTD.Prelude

/-!
# is_negligible_decay

Topic: learning   Node: 1e0632692bc9

Provenance: formalization of a published result. Source: arXiv:1402.2224

A sequence δ : ℕ → ℝ is negligible if it is nonnegative and for every c > 0, δ(n) is eventually strictly less than n^(-c).
-/

/-- A sequence δ : ℕ → ℝ is negligible if it is nonnegative and eventually bounded by n^(-c) for every c > 0. -/
def is_negligible_decay (δ : ℕ → ℝ) : Prop := (∀ n, 0 ≤ δ n) ∧
  ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ n ≥ n₀, δ n < (n : ℝ) ^ (-c)
