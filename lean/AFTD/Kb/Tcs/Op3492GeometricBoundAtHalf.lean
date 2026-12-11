import AFTD.Prelude
import AFTD.Kb.Tcs.GeometricBiasedCompetitiveRatio

/-!
# op_3492_geometric_bound_at_half

Topic: online_algorithms   Node: d53bd693f18d

Provenance: formalization of a published result. Source: arXiv:2612.17040 Sec. 3, Eq. 3

The geometric recurrence bound at parameter 1/2 satisfies geometricBiasedCompetitiveRatio (1 / 2) = 4 + 2 * Real.sqrt 2.
-/

lemma op_3492_geometric_bound_at_half_expr (r : ℝ) :
    1 + (r ^ 2 + r * Real.sqrt ((1 - 2 * (1 / 2 : ℝ)) ^ 2 * r ^ 2 + 4 * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)))) / (r - 1) =
    1 + (r ^ 2 + r) / (r - 1) := by
  have h1 : (1 - 2 * (1 / 2 : ℝ)) ^ 2 * r ^ 2 + 4 * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) = 1 := by ring
  rw [h1, Real.sqrt_one, mul_one]

lemma op_3492_geometric_bound_at_half_identity (r : ℝ) (hr : r - 1 ≠ 0) :
    1 + (r ^ 2 + r) / (r - 1) = 4 + 2 * Real.sqrt 2 + (r - 1 - Real.sqrt 2) ^ 2 / (r - 1) := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h_num : (r - 1) + (r ^ 2 + r) = (4 + 2 * Real.sqrt 2) * (r - 1) + (r - 1 - Real.sqrt 2) ^ 2 := by
    linear_combination -hsq
  calc
    1 + (r ^ 2 + r) / (r - 1) = ((r - 1) / (r - 1)) + (r ^ 2 + r) / (r - 1) := by rw [div_self hr]
    _ = ((r - 1) + (r ^ 2 + r)) / (r - 1) := by rw [← add_div]
    _ = ((4 + 2 * Real.sqrt 2) * (r - 1) + (r - 1 - Real.sqrt 2) ^ 2) / (r - 1) := by rw [h_num]
    _ = ((4 + 2 * Real.sqrt 2) * (r - 1)) / (r - 1) + (r - 1 - Real.sqrt 2) ^ 2 / (r - 1) := by rw [add_div]
    _ = 4 + 2 * Real.sqrt 2 + (r - 1 - Real.sqrt 2) ^ 2 / (r - 1) := by rw [mul_div_cancel_right₀ _ hr]

/-- The geometric recurrence bound at p = 1/2 equals 4 + 2 * sqrt(2). -/
theorem op_3492_geometric_bound_at_half :
    geometricBiasedCompetitiveRatio (1 / 2) = 4 + 2 * Real.sqrt 2 := by
  let S := {x : ℝ | ∃ r > (1 : ℝ), 1 + (r ^ 2 + r * Real.sqrt ((1 - 2 * (1 / 2 : ℝ)) ^ 2 * r ^ 2 + 4 * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)))) / (r - 1) = x}
  change sInf S = 4 + 2 * Real.sqrt 2
  have h_least : IsLeast S (4 + 2 * Real.sqrt 2) := by
    constructor
    · dsimp [S]
      refine ⟨1 + Real.sqrt 2, ?_, ?_⟩
      · have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        linarith
      · rw [op_3492_geometric_bound_at_half_expr]
        have hr : 1 + Real.sqrt 2 - 1 ≠ 0 := by
          have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
          linarith
        rw [op_3492_geometric_bound_at_half_identity (1 + Real.sqrt 2) hr]
        have : 1 + Real.sqrt 2 - 1 - Real.sqrt 2 = 0 := by ring
        rw [this, zero_pow (by norm_num), zero_div, add_zero]
    · intro x hx
      dsimp [S] at hx
      rcases hx with ⟨r, hr, rfl⟩
      rw [op_3492_geometric_bound_at_half_expr]
      have h_sub : 0 < r - 1 := sub_pos.mpr hr
      rw [op_3492_geometric_bound_at_half_identity r (ne_of_gt h_sub)]
      have : 0 ≤ (r - 1 - Real.sqrt 2) ^ 2 / (r - 1) :=
        div_nonneg (sq_nonneg _) (le_of_lt h_sub)
      linarith
  exact h_least.csInf_eq
