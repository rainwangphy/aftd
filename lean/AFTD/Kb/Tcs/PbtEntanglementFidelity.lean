import AFTD.Prelude
import AFTD.Kb.Tcs.PbtPortSignal

/-!
# pbt_entanglement_fidelity

Topic: quantum   Node: 09ff42961af7

Provenance: formalization of a published result. Source: arXiv:2612.48981 §VII.4 Eq. (46) and §VII.5 Eq. (47), with signal matrices scaled by d^(n−1) as in Eq. (1).

For any n,d : ℕ and P M : Fin n → PbtOp n d define the real score pbt_entanglement_fidelity P M to be the sum over j : Fin n of the real part of the complex trace of M j * P j, divided by (d : ℝ)^(n+1). It gives entanglement fidelity when P contains the scaled marginals and M is a measurement.
-/

open scoped MatrixOrder ComplexOrder Matrix

noncomputable def pbt_entanglement_fidelity {n d : ℕ} (P M : Fin n → PbtOp n d) : ℝ :=
  (∑ j, (Matrix.trace (M j * P j)).re) / (d : ℝ)^(n+1)
