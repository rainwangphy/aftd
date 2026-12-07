import AFTD.Prelude

/-!
# k7_minus

Topic: graphs   Node: 3d1e9b36f982

Provenance: formalization of a published result. Source: arXiv:2612.04223, Section 1

The graph K_7^- is the complete graph on 7 vertices with one edge removed.
-/

/-- The complete graph on 7 vertices with one edge removed, K7^-. -/
def k7_minus : SimpleGraph (Fin 7) := (⊤ : SimpleGraph (Fin 7)).deleteEdges {s(0, 1)}
