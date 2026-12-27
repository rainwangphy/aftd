import AFTD.Prelude
import AFTD.Kb.Physics.IsingExteriorBoundary

/-!
# ising_boundary_prob

Topic: statistical_mechanics   Node: 2360daaa19b2

Provenance: formalization of a published result. Source: Alexander-Yoshida (2000), arXiv:math/0008201

The probability of a boundary spin configuration tau : {y : ℤ × ℤ // y ∈ ising_exterior_boundary n} → Bool under the independent product measure with parameter p : ℝ, defined as the product over all y in the subtype {y : ℤ × ℤ // y ∈ ising_exterior_boundary n} of (if tau y then p else 1 - p).
-/

/-- Product probability of a boundary configuration with spin +1 probability p. -/
noncomputable def ising_boundary_prob (n : ℕ) (p : ℝ)
    (τ : {y : ℤ × ℤ // y ∈ ising_exterior_boundary n} → Bool) : ℝ :=
  ∏ y : {y : ℤ × ℤ // y ∈ ising_exterior_boundary n}, if τ y then p else 1 - p
