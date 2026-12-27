import AFTD.Prelude
import AFTD.Kb.Physics.IsingBoundaryProb
import AFTD.Kb.Physics.IsingExteriorBoundary

/-!
# ising_boundary_event_prob

Topic: statistical_mechanics   Node: 3a941cf913df

Provenance: formalization of a published result. Source: Alexander-Yoshida (2000), arXiv:math/0008201

The probability of an event E : ({y : ℤ × ℤ // y ∈ ising_exterior_boundary n} → Bool) → Prop under the independent boundary product measure with parameter p : ℝ, defined as the sum over all boundary configurations tau of if E tau then ising_boundary_prob n p tau else 0.
-/

/-- Probability of an event on exterior boundary configurations under the product measure. -/
noncomputable def ising_boundary_event_prob (n : ℕ) (p : ℝ)
    (E : ({y : ℤ × ℤ // y ∈ ising_exterior_boundary n} → Bool) → Prop) : ℝ :=
  open Classical in
  ∑ τ : {y : ℤ × ℤ // y ∈ ising_exterior_boundary n} → Bool,
    if E τ then ising_boundary_prob n p τ else 0
