import AFTD.Prelude

/-!
# dyckFredkinScalingFunction

Topic: quantum_mechanics   Node: 16ebd0c76046

Provenance: formalization of a published result. Source: arXiv:2609.09545, OP-4060

The bulk scaling function F_a(b) for integer Renyi parameter a ≥ 2 and tilt parameter b ≥ 0, given by 2/(a-1) times the integral from 0 to 1/2 of log_2(2 / (1 + tanh(b*x)^(2a) + sech(b*x)^(2a))) dx.
-/

/-- The bulk scaling function F_a(b) for the stabilizer Renyi entropy density of the tilted Dyck-Fredkin chain. -/
noncomputable def dyckFredkinScalingFunction (a : ℕ) (b : ℝ) : ℝ :=
  (2 / ((a : ℝ) - 1)) * ∫ x in (0 : ℝ)..(1 / 2 : ℝ),
    Real.logb 2 (2 / (1 + Real.tanh (b * x) ^ (2 * a) + (1 / Real.cosh (b * x)) ^ (2 * a)))
