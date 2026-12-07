import AFTD.Prelude

/-!
# three_by_three_grid

Topic: combinatorics   Node: 3dd3674fc842

Provenance: formalization of a published result. Source: arXiv:2612.02508 Definition 1.1

The 3-by-3 square grid graph Γ_3 = P_3 □ P_3 on vertices Fin 3 × Fin 3.
-/

/-- The 3-by-3 square grid graph P_3 □ P_3 on vertices Fin 3 × Fin 3. -/
def three_by_three_grid : SimpleGraph (Fin 3 × Fin 3) := (SimpleGraph.pathGraph 3).boxProd (SimpleGraph.pathGraph 3)
