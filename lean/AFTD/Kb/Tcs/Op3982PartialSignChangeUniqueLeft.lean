import AFTD.Prelude
import AFTD.Kb.Tcs.Op3982PartialSignChangeUniqueRight

/-!
# op_3982_partial_sign_change_unique_left

Topic: combinatorics   Node: 69dac5fe64f7

Provenance: helper lemma. folklore

For any sequence f : ℕ → ℝ and index n₂, there is at most one index n₁ < n₂ such that (n₁, n₂) is a sign change of f across which f vanishes (satisfying n₁ < n₂, f(n₁) * f(n₂) < 0, and f(m) = 0 for all n₁ < m < n₂).
-/

/-- For any sequence f : ℕ → ℝ and index n₂, there is at most one index n₁ < n₂ such that (n₁, n₂) is a sign change of f across which f vanishes. -/
theorem op_3982_partial_sign_change_unique_left (f : ℕ → ℝ) (n₀ n₁ n₂ : ℕ)
    (h1 : n₀ < n₂ ∧ f n₀ * f n₂ < 0 ∧ ∀ m, n₀ < m → m < n₂ → f m = 0)
    (h2 : n₁ < n₂ ∧ f n₁ * f n₂ < 0 ∧ ∀ m, n₁ < m → m < n₂ → f m = 0) :
    n₀ = n₁ := by
  rcases h1 with ⟨h1_lt, h1_prod, h1_zero⟩
  rcases h2 with ⟨h2_lt, h2_prod, h2_zero⟩
  rcases lt_trichotomy n₀ n₁ with hlt | heq | hgt
  · have hf1 : f n₁ = 0 := h1_zero n₁ hlt h2_lt
    rw [hf1, zero_mul] at h2_prod
    exact (lt_irrefl 0 h2_prod).elim
  · exact heq
  · have hf0 : f n₀ = 0 := h2_zero n₀ hgt h1_lt
    rw [hf0, zero_mul] at h1_prod
    exact (lt_irrefl 0 h1_prod).elim
