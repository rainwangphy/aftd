import AFTD.Prelude

/-!
# direction_sum_zero_of_triangle_intersections

Topic: combinatorics   Node: 02a4e9bae10d

Provenance: helper lemma. arXiv:2612.50041, Lemma 2.3

Let R be a ring and V be a module over R. For any elements x₁, x₂, x₃, s₁, s₂, s₃ ∈ V and scalars a, b, c ∈ R, if x₁ + c • s₁ = x₂ + c • s₂, x₂ + a • s₂ = x₃ + a • s₃, and x₃ + b • s₃ = x₁ + b • s₁, then (c - b) • s₁ + (a - c) • s₂ + (b - a) • s₃ = 0.
-/

/-- Summing pairwise intersection equations in a triangle yields a zero-sum linear combination of edge directions. -/
theorem direction_sum_zero_of_triangle_intersections
    {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {x₁ x₂ x₃ s₁ s₂ s₃ : V} {a b c : R}
    (h₁ : x₁ + c • s₁ = x₂ + c • s₂)
    (h₂ : x₂ + a • s₂ = x₃ + a • s₃)
    (h₃ : x₃ + b • s₃ = x₁ + b • s₁) :
    (c - b) • s₁ + (a - c) • s₂ + (b - a) • s₃ = 0 := by
  calc (c - b) • s₁ + (a - c) • s₂ + (b - a) • s₃
    _ = (x₁ + c • s₁ - (x₂ + c • s₂)) + (x₂ + a • s₂ - (x₃ + a • s₃)) + (x₃ + b • s₃ - (x₁ + b • s₁)) := by
      simp only [sub_smul]
      abel
    _ = (x₂ + c • s₂ - (x₂ + c • s₂)) + (x₃ + a • s₃ - (x₃ + a • s₃)) + (x₁ + b • s₁ - (x₁ + b • s₁)) := by
      rw [h₁, h₂, h₃]
    _ = 0 := by
      abel
