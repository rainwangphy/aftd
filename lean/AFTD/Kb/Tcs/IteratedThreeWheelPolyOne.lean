import AFTD.Prelude
import AFTD.Kb.Tcs.IteratedThreeWheelPoly

/-!
# iterated_three_wheel_poly_one

Topic: combinatorics   Node: 1ce2d1f8c230

Provenance: formalization of a published result. Source: arXiv:2612.06072, Section 1

The first iterated 3-wheel normalized genus polynomial $W_1$ is $1 + 7x$.
-/

/-- Initial value W_1 = 1 + 7X. -/
theorem iterated_three_wheel_poly_one : iterated_three_wheel_poly 1 = 1 + 7 * Polynomial.X := by first | (simp_all; done) | omega | decide | linarith | positivity | (aesop; done)
