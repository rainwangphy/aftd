import AFTD.Prelude

/-!
# subdivision_k4

Topic: graphs   Node: 49bbdca2d81d

Provenance: formalization of a published result. Source: arXiv:2612.28970 Section 5, Proposition 5.2

The subdivision S(K₄) of the complete graph K₄ on 10 vertices and 12 edges, formed by subdividing each edge of K₄ by one vertex.
-/

/-- The subdivision S(K₄) of the complete graph K₄ on 10 vertices and 12 edges. -/
def subdivision_k4 : SimpleGraph (Fin 10) := SimpleGraph.fromEdgeSet {s(0, 4), s(4, 1),
                           s(0, 5), s(5, 2),
                           s(0, 6), s(6, 3),
                           s(1, 7), s(7, 2),
                           s(1, 8), s(8, 3),
                           s(2, 9), s(9, 3)}
