import AFTD.Prelude
import AFTD.Kb.Tcs.QracAngleProjector

/-!
# qrac_angle_observable

Topic: quantum   Node: 19f13a449317

Provenance: formalization of a published result. Source: arXiv:2612.05055, Appendix F.2, Eq. (265): O_i = beta_2^{-1} P_theta D_i P_theta with beta_2 = sqrt(1 - 2/n), written on the ambient space

With n : ℕ, θ : Fin n → ℝ and i : Fin n, in this order, qrac_angle_observable n θ i is the complex matrix indexed by (Fin n → Bool) × (Fin n → Bool) equal to c • (qrac_angle_projector n θ * D_i * qrac_angle_projector n θ), where c is the complex cast of the real number 1 / Real.sqrt (1 - 2/n) and D_i = Matrix.diagonal (fun x : Fin n → Bool => if x i then (-1 : ℂ) else 1) is the bit-sign operator of the i-th bit.
-/

noncomputable def qrac_angle_observable (n : ℕ) (θ : Fin n → ℝ) (i : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := ((1 / Real.sqrt (1 - 2/(n:ℝ)) : ℝ) : ℂ) • (qrac_angle_projector n θ * Matrix.diagonal (fun x : Fin n → Bool => if x i then (-1:ℂ) else 1) * qrac_angle_projector n θ)
