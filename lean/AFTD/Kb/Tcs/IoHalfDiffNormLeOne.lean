import AFTD.Prelude

/-!
# io_half_diff_norm_le_one

Topic: online_algorithms   Node: b227de6b1afd

Provenance: helper lemma. arXiv:2612.23967 Lemma 1

For any two vectors x_star and x_hat in the Euclidean unit ball of ℝ^d, their half-difference (x_star - x_hat)/2 has Euclidean norm at most 1.
-/

/-- The half-difference of two unit ball vectors has norm at most 1 (arXiv:2612.23967, Lemma 1). -/
theorem io_half_diff_norm_le_one {d : ℕ} {x_star x_hat : EuclideanSpace ℝ (Fin d)}
    (hx_star : ‖x_star‖ ≤ 1) (hx_hat : ‖x_hat‖ ≤ 1) :
    ‖(1 / 2 : ℝ) • (x_star - x_hat)‖ ≤ 1 := by
  calc
    ‖(1 / 2 : ℝ) • (x_star - x_hat)‖ = ‖(1 / 2 : ℝ)‖ * ‖x_star - x_hat‖ := norm_smul _ _
    _ ≤ (1 / 2 : ℝ) * (‖x_star‖ + ‖x_hat‖) := by
      gcongr
      · norm_num
      · exact norm_sub_le x_star x_hat
    _ ≤ (1 / 2 : ℝ) * (1 + 1) := by gcongr
    _ = 1 := by norm_num
