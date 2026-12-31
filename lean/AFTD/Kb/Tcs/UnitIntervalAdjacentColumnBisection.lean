import AFTD.Prelude

/-!
# unit_interval_adjacent_column_bisection

Topic: online_algorithms   Node: 45b27bbbcada

Provenance: helper lemma. arXiv:2612.41520 Section 2.2

For any integer column u and any offsets δ₁, δ₂ in [1/8, 1/4], if δ₂ ≤ δ₁ then the distance between (u + 1 : ℝ) + δ₂ and (u : ℝ) + δ₁ is at most 1, and if δ₁ < δ₂ then the distance between (u + 1 : ℝ) + δ₂ and (u : ℝ) + δ₁ is strictly greater than 1.
-/

/-- Column bisection adjacency: points in adjacent columns are adjacent if offset decreases and non-adjacent if offset increases. -/
theorem unit_interval_adjacent_column_bisection (u : ℤ) (δ₁ δ₂ : ℝ)
    (h₁ : 1 / 8 ≤ δ₁ ∧ δ₁ ≤ 1 / 4) (h₂ : 1 / 8 ≤ δ₂ ∧ δ₂ ≤ 1 / 4) :
    (δ₂ ≤ δ₁ → |(u + 1 : ℝ) + δ₂ - ((u : ℝ) + δ₁)| ≤ 1) ∧
    (δ₁ < δ₂ → 1 < |(u + 1 : ℝ) + δ₂ - ((u : ℝ) + δ₁)|) := by
  have heq : (u + 1 : ℝ) + δ₂ - ((u : ℝ) + δ₁) = 1 + δ₂ - δ₁ := by
    ring
  rw [heq]
  constructor
  · intro h
    have hpos : 0 ≤ 1 + δ₂ - δ₁ := by linarith [h₁.1, h₂.2]
    rw [abs_of_nonneg hpos]
    linarith
  · intro h
    have hpos : 0 ≤ 1 + δ₂ - δ₁ := by linarith [h₁.1, h₂.2]
    rw [abs_of_nonneg hpos]
    linarith
