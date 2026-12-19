import AFTD.Prelude
import AFTD.Kb.Tcs.ThetaThreeThreeThreeNotPackingOneTwoThreeThree
import AFTD.Kb.Tcs.ThetaThreeThreeThreeNotPackingTwoTwoTwoThree
import AFTD.Kb.Tcs.SubdivisionK4NotPackingOneTwoTwoFour
import AFTD.Kb.Tcs.TriangularPrismNotPackingOneTwoTwoThree
import AFTD.Kb.Tcs.SimpleGraphIsPackingColorable
import AFTD.Kb.Tcs.SubdivisionK4
import AFTD.Kb.Tcs.TriangularPrism
import AFTD.Kb.Tcs.ThetaThreeThreeThree

/-!
# packing_coloring_subcubic_sharpness

Topic: graphs   Node: fdeb7c55b018

Provenance: formalization of a published result. Source: arXiv:2612.28970 Proposition 5.2

Sharpness of packing (1,2,2,3)-coloring bounds for subcubic graphs: the theta graph θ(3,3,3) has no packing (1,2,3,3)-coloring and no packing (2,2,2,3)-coloring; the subdivision S(K₄) of K₄ has no packing (1,2,2,4)-coloring; and the triangular prism K₃ □ K₂ has no packing (1,2,2,3)-coloring.
-/

/-- Sharpness of packing (1,2,2,3)-coloring bounds for subcubic graphs (Proposition 5.2). -/
theorem packing_coloring_subcubic_sharpness :
    ¬ simple_graph_is_packing_colorable theta_three_three_three ![1, 2, 3, 3] ∧
    ¬ simple_graph_is_packing_colorable theta_three_three_three ![2, 2, 2, 3] ∧
    ¬ simple_graph_is_packing_colorable subdivision_k4 ![1, 2, 2, 4] ∧
    ¬ simple_graph_is_packing_colorable triangular_prism ![1, 2, 2, 3] := by
  exact ⟨theta_three_three_three_not_packing_one_two_three_three,
    theta_three_three_three_not_packing_two_two_two_three,
    subdivision_k4_not_packing_one_two_two_four,
    triangular_prism_not_packing_one_two_two_three⟩
