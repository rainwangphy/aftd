import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.G3Vertex
import AFTD.Kb.GameTheoryEconomics.G3Edge

/-!
# g3_is_play

Topic: combinatorial_games   Node: 5478ca9b597f

Provenance: formalization of a published result. Source: arXiv:2611.38855 Definition 2.1, Definition 2.2

A play in the game G3 is an infinite sequence p : ℕ → G3Vertex starting at G3Vertex.s such that every transition (p n, p (n + 1)) is an edge in g3_edge.
-/

/-- Predicate that an infinite sequence of vertices is a valid play starting at s in G3. -/
def g3_is_play (p : ℕ → G3Vertex) : Prop := p 0 = G3Vertex.s ∧ ∀ n, g3_edge (p n) (p (n + 1)) = true
