import AFTD.Prelude
import AFTD.Kb.Tcs.StaircaseMarkedPoly

/-!
# staircaseMarkedCoeff

Topic: combinatorics   Node: b838b9c96175

Provenance: formalization of a published result. Source: arXiv:2612.01900 Eq (1.2)

For natural numbers k, L, and m, the coefficient polynomial staircaseMarkedCoeff k L m : Polynomial ℤ is the m-th coefficient of staircaseMarkedPoly k L.
-/

/-- The coefficient f_{k,L,m}(β) of q^m in the staircase-marked partition polynomial. -/
noncomputable def staircaseMarkedCoeff (k L m : ℕ) : Polynomial ℤ := (staircaseMarkedPoly k L).coeff m
