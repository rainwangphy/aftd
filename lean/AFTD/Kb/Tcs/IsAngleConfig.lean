import AFTD.Prelude

/-!
# is_angle_config

Topic: quantum   Node: 554fd4c21bbd

Provenance: formalization of a published result. Source: arXiv:2612.05055 Eq. (246)

An angle configuration θ ∈ ℝ^n satisfies the condition that sum_{j=1}^n e^{2i θ_j} = 0.
-/

open scoped BigOperators in
/-- The angle configuration condition sum_{j=1}^n e^{2i theta_j} = 0. -/
def is_angle_config (n : ℕ) (θ : Fin n → ℝ) : Prop := ∑ j : Fin n, Complex.exp (2 * Complex.I * (θ j : ℂ)) = 0
