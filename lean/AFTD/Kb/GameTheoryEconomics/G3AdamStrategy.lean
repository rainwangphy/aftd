import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.G3Vertex
import AFTD.Kb.GameTheoryEconomics.G3Edge
import AFTD.Kb.GameTheoryEconomics.G3IsAdam

/-!
# G3AdamStrategy

Topic: combinatorial_games   Node: 6f773cafa418

Provenance: formalization of a published result. Source: arXiv:2611.38855 Definitions 2.5, 2.6

A structure G3AdamStrategy parameterized by a type M : Type* with fields init : M, step : M → G3Vertex → G3Vertex → M, choice : G3Vertex → M → G3Vertex, and choice_edge : ∀ (v : G3Vertex) (q : M), g3_is_adam v = true → g3_edge v (choice v q) = true.
-/

/-- Adam's strategy with finite memory structure M in G3. -/
structure G3AdamStrategy (M : Type*) where
  init : M
  step : M → G3Vertex → G3Vertex → M
  choice : G3Vertex → M → G3Vertex
  choice_edge : ∀ (v : G3Vertex) (q : M), g3_is_adam v = true →
    g3_edge v (choice v q) = true
