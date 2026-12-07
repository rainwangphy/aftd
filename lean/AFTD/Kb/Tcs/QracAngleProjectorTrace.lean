import AFTD.Prelude
import AFTD.Kb.Tcs.QracAngleProjector
import AFTD.Kb.Tcs.IsAngleConfig
import AFTD.Kb.Tcs.QracParityOperator
import AFTD.Kb.Tcs.QracCliffordGenerator
import AFTD.Kb.Tcs.QracCliffordGeneratorAnticommute
import AFTD.Kb.Tcs.QracCliffordGeneratorMulSelf
import AFTD.Kb.Tcs.QracCanonicalProjectorIdempotent
import AFTD.Kb.Tcs.QracAngleProjectorIdempotent

/-!
# qrac_angle_projector_trace

Topic: quantum   Node: 867afd880c2f

Provenance: formalization of a published result. Source: arXiv:2612.05055, Appendix F.1, Eq. (253)-(254): rank P_theta = Tr P_theta = 2^(n-2)

For every n ≥ 2 and every θ : Fin n → ℝ with is_angle_config n θ (that is, ∑ j, exp(2 i θ_j) = 0), the trace of qrac_angle_projector n θ is the complex number 2^(n-2).
-/

theorem qrac_angle_projector_trace (n : ℕ) (hn : 2 ≤ n) (θ : Fin n → ℝ) (hθ : is_angle_config n θ) :
    (qrac_angle_projector n θ).trace = ((2:ℂ))^(n-2) := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, QracAngle.proj_diag n (by omega) θ hθ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp [pow_succ]
  ring
