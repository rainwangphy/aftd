import AFTD.Prelude
import AFTD.Kb.Tcs.IteratedThreeWheelPoly
import AFTD.Kb.Tcs.IteratedThreePrismPoly

/-!
# iterated_three_wheel_genus_increasing_poly

Topic: combinatorics   Node: 3d59772b0fb6

Provenance: formalization of a published result. Source: arXiv:2612.06072, Section 3

The genus-increasing embedding polynomial g_n = (4 W_n - P_n)/(1 - x) of the iterated 3-wheel.
-/

/-- Genus-increasing embedding polynomial g_n = (4 W_n - P_n)/(1 - x). -/
noncomputable def iterated_three_wheel_genus_increasing_poly (n : ℕ) : Polynomial ℝ := (4 * iterated_three_wheel_poly n - iterated_three_prism_poly n) / (1 - Polynomial.X)
