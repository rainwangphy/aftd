import AFTD.Prelude

/-!
# pgm_squared_norm_bit_operator

Topic: quantum   Node: 7246b162d0ad

Provenance: helper lemma. arXiv:2612.05055 Eq. (61) and Appendix D.1

For any complex matrices Δ and S_inv_fourth, the trace of (S_inv_fourth * Δ * S_inv_fourth)^2 equals the trace of Δ * (S_inv_fourth^2) * Δ * (S_inv_fourth^2).
-/

/-- Cyclicity of trace relating the squared norm of the transformed bit difference operator to the PGM bias. -/
theorem pgm_squared_norm_bit_operator {d : Type*} [Fintype d] [DecidableEq d]
    (Δ S_inv_fourth : Matrix d d ℂ) :
    let B := S_inv_fourth * Δ * S_inv_fourth
    (B ^ 2).trace = (Δ * (S_inv_fourth ^ 2) * Δ * (S_inv_fourth ^ 2)).trace := by
  dsimp only
  rw [pow_two]
  calc
    ((S_inv_fourth * Δ * S_inv_fourth) * (S_inv_fourth * Δ * S_inv_fourth)).trace =
        (S_inv_fourth * (Δ * S_inv_fourth ^ 2 * Δ * S_inv_fourth)).trace := by
      noncomm_ring
    _ = ((Δ * S_inv_fourth ^ 2 * Δ * S_inv_fourth) * S_inv_fourth).trace := by
      rw [Matrix.trace_mul_comm]
    _ = (Δ * S_inv_fourth ^ 2 * Δ * S_inv_fourth ^ 2).trace := by
      noncomm_ring
