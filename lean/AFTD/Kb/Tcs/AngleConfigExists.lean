import AFTD.Prelude
import AFTD.Kb.Tcs.IsAngleConfig

/-!
# angle_config_exists

Topic: quantum   Node: fcfdac66b281

Provenance: formalization of a published result. Source: arXiv:2612.05055 Appendix F.1

For every n ≥ 4, there exists an angle configuration θ ∈ ℝ^n such that sum_{j=1}^n e^{2i θ_j} = 0.
-/

/-- For every n ≥ 4, there exists an angle configuration satisfying sum_{j=1}^n e^{2i theta_j} = 0. -/
theorem angle_config_exists (n : ℕ) (hn : 4 ≤ n) :
    ∃ θ : Fin n → ℝ, is_angle_config n θ := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : 1 < n := by omega
  refine ⟨fun j => (j : ℝ) * Real.pi / n, ?_⟩
  unfold is_angle_config
  have hζ := Complex.isPrimitiveRoot_exp n hn0
  have key : ∀ j : Fin n, Complex.exp (2 * Complex.I * ↑((j : ℝ) * Real.pi / n)) =
      (Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)) ^ (j : ℕ) := by
    intro j
    have harg : 2 * Complex.I * ↑((j : ℝ) * Real.pi / n) =
        (j : ℕ) * (2 * ↑Real.pi * Complex.I / ↑n) := by
      push_cast
      ring
    rw [harg, Complex.exp_nat_mul]
  simp only [key]
  rw [Fin.sum_univ_eq_sum_range (fun i => (Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)) ^ i) n]
  exact hζ.geom_sum_eq_zero hn1
