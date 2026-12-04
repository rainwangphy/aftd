import AFTD.Prelude
import AFTD.Kb.Tcs.HasOffDiagonalRado
import AFTD.Kb.Tcs.LinearEquation
import AFTD.Kb.Tcs.UnitFractionEquation

/-!
# rado_lin_unit

Topic: combinatorics   Node: 3752cd6caead

Provenance: formalization of a published result. Source: arXiv:2612.02949, Section 1

For natural numbers k and l, rado_lin_unit k l is the infimum of the set of positive integers n such that has_off_diagonal_rado (linear_equation k) (unit_fraction_equation l) n holds.
-/

/-- The off-diagonal Rado number f(L_k, U_l) for the linear equation L_k and unit-fraction equation U_l. -/
noncomputable def rado_lin_unit (k l : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ has_off_diagonal_rado (linear_equation k) (unit_fraction_equation l) n}
