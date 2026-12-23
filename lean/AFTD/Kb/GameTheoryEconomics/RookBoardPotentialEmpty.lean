import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RookBoardPotential
import AFTD.Kb.GameTheoryEconomics.RookBoardNu
import AFTD.Kb.GameTheoryEconomics.RookBoardDegLe
import AFTD.Kb.GameTheoryEconomics.ProjectivePlaneOrderGeThreeTwoTurnGainOneBound

/-!
# rook_board_potential_empty

Topic: combinatorial_games   Node: f0c04c064020

Provenance: helper lemma. step towards sum_color_cost_box_prod_complete_graphs

The degree-layer potential of the empty board is 0.
-/

/-- Phi(∅) = 0. -/
theorem rook_board_potential_empty (m n : ℕ) : rookBoardPotential m n ∅ = 0 := by first | exact projective_plane_order_ge_three_two_turn_gain_one_bound | (apply projective_plane_order_ge_three_two_turn_gain_one_bound <;> assumption) | (apply projective_plane_order_ge_three_two_turn_gain_one_bound <;> simp_all) | simpa using projective_plane_order_ge_three_two_turn_gain_one_bound | (simp only [rookBoardPotential] at *; first | exact projective_plane_order_ge_three_two_turn_gain_one_bound | (apply projective_plane_order_ge_three_two_turn_gain_one_bound <;> assumption) | (apply projective_plane_order_ge_three_two_turn_gain_one_bound <;> simp_all) | simpa using projective_plane_order_ge_three_two_turn_gain_one_bound)
