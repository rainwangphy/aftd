import AFTD.Prelude

/-!
# discrete_exponential_dawson_sankoff_coefficient_pos

Topic: approximation   Node: 1c327a3e5727

Provenance: helper lemma. arXiv:2612.14603, A Self-Contained 4/5-Approximation for General Weighted MAX-SAT, Lemma 2.3 (positivity of B_s), serving Theorem 1.1 (PR-2578)

For real 0 < r < 1 and an integer s ≥ 1, B_s = (1 − (s+1) r^s + s r^(s+1)) / (s(s+1)) is positive.
-/

theorem discrete_exponential_dawson_sankoff_coefficient_pos (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (s : ℕ) (hs : 1 ≤ s) :
    0 < (1 - ((s : ℝ) + 1) * r ^ s + (s : ℝ) * r ^ (s + 1)) / ((s : ℝ) * ((s : ℝ) + 1)) := by
  have hN : ∀ k : ℕ, 0 < 1 - (((k + 1 : ℕ) : ℝ) + 1) * r ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * r ^ (k + 1 + 1) := by
    intro k
    induction k with
    | zero =>
      have h2 : 0 < (1 - r) ^ 2 := by
        have : 0 < 1 - r := by linarith
        positivity
      have key : 1 - (((0 + 1 : ℕ) : ℝ) + 1) * r ^ (0 + 1) + ((0 + 1 : ℕ) : ℝ) * r ^ (0 + 1 + 1) = (1 - r) ^ 2 := by
        push_cast; ring
      rw [key]; exact h2
    | succ k ih =>
      have h3 : 0 < ((k : ℝ) + 2) * r ^ (k + 1) * (1 - r) ^ 2 := by
        have : 0 < 1 - r := by linarith
        positivity
      have key : (1 - (((k + 1 + 1 : ℕ) : ℝ) + 1) * r ^ (k + 1 + 1) + ((k + 1 + 1 : ℕ) : ℝ) * r ^ (k + 1 + 1 + 1))
          = (1 - (((k + 1 : ℕ) : ℝ) + 1) * r ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * r ^ (k + 1 + 1))
            + ((k : ℝ) + 2) * r ^ (k + 1) * (1 - r) ^ 2 := by
        push_cast; ring
      rw [key]; linarith
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have h := hN k
  exact div_pos h (by positivity)
