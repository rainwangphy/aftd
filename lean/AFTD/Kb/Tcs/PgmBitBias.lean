import AFTD.Prelude

/-!
# pgm_bit_bias

Topic: quantum   Node: f0a5ebfe10e5

Provenance: formalization of a published result. Source: arXiv:2612.05055 Eq. (61)

The pretty-good measurement bit bias is the real part of the trace of Delta * S^{-1/2} * Delta * S^{-1/2}.
-/

/-- The pretty-good measurement (PGM) bit bias. -/
noncomputable def pgm_bit_bias {d : Type*} [Fintype d] [DecidableEq d] (Δ S_inv_sqrt : Matrix d d ℂ) : ℝ := ((Δ * S_inv_sqrt * Δ * S_inv_sqrt).trace).re
