import AFTD.Prelude

/-!
# triangular_prism

Topic: graphs   Node: 4d472808de25

Provenance: formalization of a published result. Source: arXiv:2612.28970 Section 5, Proposition 5.2

The triangular prism graph K₃ □ K₂ on 6 vertices, defined as the Cartesian box product of K₃ and K₂.
-/

/-- The triangular prism graph K₃ □ K₂ defined as the Cartesian product of K₃ and K₂. -/
def triangular_prism : SimpleGraph (Fin 3 × Fin 2) := SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2)
