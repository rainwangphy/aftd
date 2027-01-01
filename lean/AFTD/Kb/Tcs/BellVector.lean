import AFTD.Prelude

/-!
# bell_vector

Topic: quantum   Node: e279ddd20348

Provenance: formalization of a published result. Source: arXiv:2612.48981, Section II.1, Equation (1)

The canonical maximally entangled Bell state vector Phi_d on two d-dimensional registers, defined by (1 / sqrt(d)) * sum_{a=1}^d |a, a>.
-/

/-- The canonical maximally entangled Bell state vector on two d-dimensional registers. -/
noncomputable def bell_vector (d : ℕ) : Fin d × Fin d → ℂ := fun ⟨a, c⟩ => if a = c then (1 / (Real.sqrt d : ℂ)) else 0
