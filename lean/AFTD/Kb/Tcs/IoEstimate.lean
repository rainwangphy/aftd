import AFTD.Prelude

/-!
# io_estimate

Topic: online_algorithms   Node: 6d10d6e6574a

Provenance: formalization of a published result. Source: arXiv:2612.23967 Eq. 1

The normalized estimate vector in ℝ^d defined from query point p by w_hat = p / max(1, ‖p‖₁) if p ≠ 0, and w_hat = -e₁ if p = 0.
-/

/-- Normalized estimate vector w_hat from query p (arXiv:2612.23967, Eq. 1). -/
noncomputable def io_estimate {d : ℕ} (hd : 1 ≤ d) (p : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := if p = 0 then - EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  else (max 1 (∑ i : Fin d, |p i|))⁻¹ • p
