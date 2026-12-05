import AFTD.Prelude
import AFTD.Kb.ExceptionalGroupedOdeForcesZero

/-!
# exceptional_grouped_two_polynomial_inversion

Topic: algebra   Node: 974c90a74911

Provenance: helper lemma. Polynomial inversion for a grouped-tree stress family related to arXiv:2612.02091v1, Conjecture 4.4.

The only pair of rational polynomials satisfying the displayed two coupled differential identities is the zero pair.
-/

open Polynomial in
theorem exceptional_grouped_two_polynomial_inversion (H C' : ℚ[X])
    (h1 : (1+X^2)*H.derivative + X*H + 3*X*C' = 0)
    (h2 : 2*X*H.derivative + (2-3*X)*C' = 0) : H = 0 ∧ C' = 0 := by
  have ode : (2 - 3*X - 4*X^2 - 3*X^3) * H.derivative + X*(2-3*X)*H = 0 := by
    linear_combination (2-3*X)*h1 - 3*X*h2
  have hz := exceptional_grouped_ode_forces_zero H ode
  subst H
  simp only [derivative_zero, mul_zero, zero_add] at h2
  have hp : (2-3*X : ℚ[X]) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : ℚ[X] => p.coeff 0) h
    norm_num at hc
  exact ⟨rfl, (mul_eq_zero.mp h2).resolve_left hp⟩
