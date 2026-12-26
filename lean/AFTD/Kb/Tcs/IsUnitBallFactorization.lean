import AFTD.Prelude

/-!
# is_unit_ball_factorization

Topic: algorithms   Node: c88e5686021d

Provenance: formalization of a published result. Source: arXiv:2612.40672:215

A matrix P on Equiv.Perm (Fin n) is a unit-ball vector factorization if there exists a Euclidean space and vectors u(π), v(π) in the closed unit ball such that P(π, σ) = ⟨u(π), v(σ)⟩ for all π, σ.
-/

open scoped InnerProductSpace in
/-- A matrix is a unit-ball factorization if P(π, σ) = ⟨u_π, v_σ⟩ for vectors in the unit ball of a Euclidean space. -/
def is_unit_ball_factorization (n : ℕ) (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ) : Prop := ∃ (k : ℕ) (u v : Equiv.Perm (Fin n) → EuclideanSpace ℝ (Fin k)),
    (∀ π, u π ∈ Metric.closedBall 0 1) ∧
    (∀ π, v π ∈ Metric.closedBall 0 1) ∧
    ∀ π σ, P π σ = ⟪u π, v σ⟫_ℝ
