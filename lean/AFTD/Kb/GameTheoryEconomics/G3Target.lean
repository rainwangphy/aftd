import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.G3Vertex

/-!
# g3_target

Topic: combinatorial_games   Node: c439cc7eb89e

Provenance: formalization of a published result. Source: arXiv:2611.38855 Example 3.1

The target set function g3_target : Fin 5 → Set G3Vertex mapping index 0 to {G3Vertex.a1, G3Vertex.b1}, index 1 to {G3Vertex.a2, G3Vertex.b2}, index 2 to {G3Vertex.a3, G3Vertex.b3}, index 3 to {G3Vertex.a4, G3Vertex.b4}, and index 4 to {G3Vertex.a5, G3Vertex.b5}.
-/

/-- The target set function of G3 mapping Fin 5 to size-two sets. -/
def g3_target (j : Fin 5) : Set G3Vertex := match j with
  | ⟨0, _⟩ => {G3Vertex.a1, G3Vertex.b1}
  | ⟨1, _⟩ => {G3Vertex.a2, G3Vertex.b2}
  | ⟨2, _⟩ => {G3Vertex.a3, G3Vertex.b3}
  | ⟨3, _⟩ => {G3Vertex.a4, G3Vertex.b4}
  | ⟨4, _⟩ => {G3Vertex.a5, G3Vertex.b5}
