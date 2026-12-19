import AFTD.Prelude

/-!
# op_3982_partial_sign_change_unique_right

Topic: combinatorics   Node: 0f4eee8a5e0e

Provenance: helper lemma. folklore

For any sequence f : ℕ → ℝ and index n₁, there is at most one index n₂ such that (n₁, n₂) is a sign change of f across which f vanishes.
-/

/-- A sign change of a sequence is uniquely determined by its left endpoint. -/
theorem op_3982_partial_sign_change_unique_right (f : ℕ → ℝ) (n₁ n₂ n₃ : ℕ)
    (h1 : n₁ < n₂ ∧ f n₁ * f n₂ < 0 ∧ ∀ m, n₁ < m → m < n₂ → f m = 0)
    (h2 : n₁ < n₃ ∧ f n₁ * f n₃ < 0 ∧ ∀ m, n₁ < m → m < n₃ → f m = 0) :
    n₂ = n₃ := by
  rcases h1 with ⟨h1_lt, h1_prod, h1_zero⟩
  rcases h2 with ⟨h2_lt, h2_prod, h2_zero⟩
  rcases lt_trichotomy n₂ n₃ with hlt | heq | hgt
  · have hf2 : f n₂ = 0 := h2_zero n₂ h1_lt hlt
    rw [hf2, mul_zero] at h1_prod
    exact (lt_irrefl 0 h1_prod).elim
  · exact heq
  · have hf3 : f n₃ = 0 := h1_zero n₃ h2_lt hgt
    rw [hf3, mul_zero] at h2_prod
    exact (lt_irrefl 0 h2_prod).elim
