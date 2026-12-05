import AFTD.Prelude

/-!
# discounted_recovery_bound

Topic: automata   Node: c4ddbe364acc

Provenance: formalization of a published result. Source: arXiv:2612.01332 Section 3

For real numbers m and lambda, discounted_recovery_bound m lambda is defined as the real number m * lambda / (lambda - 1).
-/

/-- The recovery bound B = m * λ / (λ - 1) for parameters m and λ. -/
noncomputable def discounted_recovery_bound (m lambda : ℝ) : ℝ := m * lambda / (lambda - 1)
