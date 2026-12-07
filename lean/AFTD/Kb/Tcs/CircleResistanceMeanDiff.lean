import AFTD.Prelude
import AFTD.Kb.Tcs.CircleResistancePotential

/-!
# circle_resistance_mean_diff

Topic: graphs   Node: 0643fc20496c

Provenance: formalization of a published result. Source: OP-3097

For a natural number k and points a : Fin k → ℝ, circle_resistance_mean_diff k a is the double interval integral with respect to x and y from 0 to 1 of |circle_resistance_potential k a x - circle_resistance_potential k a y|.
-/

/-- The mean absolute difference (pairwise variation) of the circle resistance potential U_a over [0, 1] x [0, 1]. -/
noncomputable def circle_resistance_mean_diff (k : ℕ) (a : Fin k → ℝ) : ℝ := ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, |circle_resistance_potential k a x - circle_resistance_potential k a y|
