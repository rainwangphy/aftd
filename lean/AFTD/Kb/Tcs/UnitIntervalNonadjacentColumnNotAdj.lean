import AFTD.Prelude

/-!
# unit_interval_nonadjacent_column_not_adj

Topic: online_algorithms   Node: 42097d152f77

Provenance: helper lemma. arXiv:2612.41520 Section 2.1

For any integer columns u and v with |u - v| ≥ 2, and any offsets δ₁, δ₂ in [1/8, 1/4], the distance between (u : ℝ) + δ₁ and (v : ℝ) + δ₂ is strictly greater than 1.
-/

/-- Points in non-adjacent columns have distance strictly greater than 1. -/
theorem unit_interval_nonadjacent_column_not_adj (u v : ℤ) (δ₁ δ₂ : ℝ)
    (h₁ : 1 / 8 ≤ δ₁ ∧ δ₁ ≤ 1 / 4) (h₂ : 1 / 8 ≤ δ₂ ∧ δ₂ ≤ 1 / 4)
    (hdist : 2 ≤ |u - v|) :
    1 < |(u : ℝ) + δ₁ - ((v : ℝ) + δ₂)| := by
  rw [lt_abs]
  rcases le_abs'.mp hdist with hle | hge
  · right
    have : (u : ℝ) - (v : ℝ) ≤ -2 := by exact_mod_cast hle
    linarith
  · left
    have : (2 : ℝ) ≤ (u : ℝ) - (v : ℝ) := by exact_mod_cast hge
    linarith
