import AFTD.Prelude

/-!
# unit_interval_same_column_adj

Topic: online_algorithms   Node: 5f4c9476d882

Provenance: helper lemma. arXiv:2612.41520 Section 2.1

For any integer column u and any two offsets δ₁, δ₂ in [1/8, 1/4], the distance between (u : ℝ) + δ₁ and (u : ℝ) + δ₂ is at most 1.
-/

/-- Points in the same column are adjacent under the bisection interval bounds. -/
theorem unit_interval_same_column_adj (u : ℤ) (δ₁ δ₂ : ℝ)
    (h₁ : 1 / 8 ≤ δ₁ ∧ δ₁ ≤ 1 / 4) (h₂ : 1 / 8 ≤ δ₂ ∧ δ₂ ≤ 1 / 4) :
    |(u : ℝ) + δ₁ - ((u : ℝ) + δ₂)| ≤ 1 := by
  have h : (u : ℝ) + δ₁ - ((u : ℝ) + δ₂) = δ₁ - δ₂ := by ring
  rw [h, abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
