import AFTD.Prelude

/-!
# bell_reference_vec

Topic: quantum   Node: f36b3247f6a5

Provenance: formalization of a published result. Source: arXiv:2612.01489, Eq. 11

The maximally entangled state |Phi_d> in dimension d has amplitude 1/sqrt(d) on diagonal basis states (a0, a0) and 0 elsewhere.
-/

/-- Components of the maximally entangled state Phi_d of local dimension d (arXiv:2612.01489 Eq. 11). -/
noncomputable def bell_reference_vec (d : ℕ) (a0 b0 : Fin d) : ℂ := if a0 = b0 then (1 / Real.sqrt (d : ℝ) : ℂ) else 0
