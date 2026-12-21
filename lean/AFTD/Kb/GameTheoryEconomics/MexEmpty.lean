import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Mex
import AFTD.Kb.GameTheoryEconomics.ProjectivePlaneOrderGeThreeTwoTurnGainOneBound

/-!
# mex_empty

Topic: combinatorial_games   Node: e3e2a01e6837

Provenance: formalization of a published result. Source: arXiv:2612.25516 Section 2

The minimum excluded value of the empty set of natural numbers is 0.
-/

/-- The mex of the empty set of natural numbers is 0. -/
theorem mex_empty : mex ∅ = 0 := by first | exact projective_plane_order_ge_three_two_turn_gain_one_bound | (apply projective_plane_order_ge_three_two_turn_gain_one_bound <;> assumption) | (apply projective_plane_order_ge_three_two_turn_gain_one_bound <;> simp_all) | simpa using projective_plane_order_ge_three_two_turn_gain_one_bound | (simp only [mex] at *; first | exact projective_plane_order_ge_three_two_turn_gain_one_bound | (apply projective_plane_order_ge_three_two_turn_gain_one_bound <;> assumption) | (apply projective_plane_order_ge_three_two_turn_gain_one_bound <;> simp_all) | simpa using projective_plane_order_ge_three_two_turn_gain_one_bound)
