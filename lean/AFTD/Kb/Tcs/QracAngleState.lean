import AFTD.Prelude
import AFTD.Kb.Tcs.QracAngleProjector

/-!
# qrac_angle_state

Topic: quantum   Node: edd88f703ada

Provenance: formalization of a published result. Source: arXiv:2612.05055, Appendix F.1, Eq. (255): |psi_x> = 2 P_theta |x>, rho_x = |psi_x><psi_x|

With n : ℕ, θ : Fin n → ℝ and x : Fin n → Bool, in this order, qrac_angle_state n θ x is the complex matrix indexed by (Fin n → Bool) × (Fin n → Bool) whose (y, z) entry is 4 * (qrac_angle_projector n θ) y x * star ((qrac_angle_projector n θ) z x), where star is complex conjugation. It is the rank-one operator |ψ_x><ψ_x| of the vector ψ_x = 2 P_θ |x>, whose y-th coordinate is 2 * (qrac_angle_projector n θ) y x, written on the ambient space with basis the bit strings Fin n → Bool.
-/

noncomputable def qrac_angle_state (n : ℕ) (θ : Fin n → ℝ) (x : Fin n → Bool) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := fun y z => 4 * qrac_angle_projector n θ y x * star (qrac_angle_projector n θ z x)
