import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AddPendantEdge

/-!
# pendant_triangle

Topic: combinatorics   Node: 9340ce86ee36

Provenance: formalization of a published result. Source: arXiv:2612.29928, Section 1

pendant_triangle is the simple graph S₃⁺ on Option (Fin 3) obtained by attaching an extra pendant edge at vertex 0 to the complete graph on Fin 3.
-/

/-- The pendant triangle S_3^+ obtained by attaching a pendant edge to a triangle. -/
def pendant_triangle : SimpleGraph (Option (Fin 3)) :=
  add_pendant_edge (⊤ : SimpleGraph (Fin 3)) 0
