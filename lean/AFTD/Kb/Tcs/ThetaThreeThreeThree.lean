import AFTD.Prelude

/-!
# theta_three_three_three

Topic: graphs   Node: 9a08d22b5bf1

Provenance: formalization of a published result. Source: arXiv:2612.28970 Section 5, Proposition 5.2

The simple graph theta_three_three_three on vertex set Fin 8 with edges {0, 2}, {2, 3}, {3, 1}, {0, 4}, {4, 5}, {5, 1}, {0, 6}, {6, 7}, and {7, 1}, representing three internally disjoint paths of length 3 connecting vertex 0 and vertex 1.
-/

/-- The theta graph θ(3,3,3) on vertex set Fin 8 with edges connecting 0 and 1 via three paths of length 3. -/
def theta_three_three_three : SimpleGraph (Fin 8) := SimpleGraph.fromEdgeSet {s(0, 2), s(2, 3), s(3, 1),
                           s(0, 4), s(4, 5), s(5, 1),
                           s(0, 6), s(6, 7), s(7, 1)}
