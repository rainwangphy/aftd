import AFTD.Prelude

/-!
# depolarizing_beta_sq_identity

Topic: information   Node: 303cf2305b3e

Provenance: formalization of a published result. Source: arXiv:2612.27233, Eq. (12)

For every real lambda, (2 * lambda - 1)^2 * (lambda + 1)^2 - (1 + 3 * lambda) * (1 - lambda) = 4 * lambda * (lambda^3 + lambda^2 - 1).
-/

/-- Algebraic identity relating the squared equation beta = lambda^2 to the cubic lambda^3 + lambda^2 - 1. -/
theorem depolarizing_beta_sq_identity (lam : ℝ) :
    (2 * lam - 1) ^ 2 * (lam + 1) ^ 2 - (1 + 3 * lam) * (1 - lam) =
      4 * lam * (lam ^ 3 + lam ^ 2 - 1) := by first | (simp_all; done) | omega | decide | linarith | positivity | (aesop; done)
