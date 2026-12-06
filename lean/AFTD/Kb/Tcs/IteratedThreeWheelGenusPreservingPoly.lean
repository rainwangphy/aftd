import AFTD.Prelude
import AFTD.Kb.Tcs.IteratedThreeWheelPoly
import AFTD.Kb.Tcs.IteratedThreePrismPoly

/-!
# iterated_three_wheel_genus_preserving_poly

Topic: combinatorics   Node: 1353806a1b35

Provenance: formalization of a published result. Source: arXiv:2612.06072, Section 3

The genus-preserving embedding polynomial f_n = (P_n - 4x W_n)/(1 - x) of the iterated 3-wheel.
-/

/-- Genus-preserving embedding polynomial f_n = (P_n - 4x W_n)/(1 - x). -/
noncomputable def iterated_three_wheel_genus_preserving_poly (n : ℕ) : Polynomial ℝ := (iterated_three_prism_poly n - 4 * Polynomial.X * iterated_three_wheel_poly n) / (1 - Polynomial.X)
