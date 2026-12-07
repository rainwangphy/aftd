import AFTD.Prelude
import AFTD.Kb.Tcs.QracAngleState
import AFTD.Kb.Tcs.IsAngleConfig
import AFTD.Kb.Tcs.QracAngleProjector
import AFTD.Kb.Tcs.QracParityOperator
import AFTD.Kb.Tcs.QracCliffordGenerator
import AFTD.Kb.Tcs.QracCliffordGeneratorAnticommute
import AFTD.Kb.Tcs.QracCliffordGeneratorMulSelf
import AFTD.Kb.Tcs.QracCanonicalProjectorIdempotent
import AFTD.Kb.Tcs.QracAngleProjectorIdempotent

/-!
# qrac_angle_state_trace

Topic: quantum   Node: aa5a6ca57788

Provenance: formalization of a published result. Source: arXiv:2612.05055, Appendix F.1, after Eq. (255): each state vector is normalized

For every n ≥ 2, every θ : Fin n → ℝ with is_angle_config n θ (that is, ∑ j, exp(2 i θ_j) = 0), and every bit string x : Fin n → Bool, the matrix qrac_angle_state n θ x has trace 1.
-/

theorem qrac_angle_state_trace (n : ℕ) (hn : 2 ≤ n) (θ : Fin n → ℝ) (hθ : is_angle_config n θ) (x : Fin n → Bool) :
    (qrac_angle_state n θ x).trace = 1 := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, qrac_angle_state]
  have h : ∀ y : Fin n → Bool, 4 * qrac_angle_projector n θ y x * star (qrac_angle_projector n θ y x) =
      4 * (qrac_angle_projector n θ x y * qrac_angle_projector n θ y x) := by
    intro y; rw [QracAngle.proj_star n (by omega) θ hθ]; ring
  simp only [h]
  rw [← Finset.mul_sum, ← Matrix.mul_apply, QracAngle.proj_idem n (by omega) θ hθ,
    QracAngle.proj_diag n (by omega) θ hθ]
  norm_num
