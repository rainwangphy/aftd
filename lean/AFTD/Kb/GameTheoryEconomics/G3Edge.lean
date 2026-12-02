import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.G3Vertex

/-!
# g3_edge

Topic: combinatorial_games   Node: e8d0033a7af7

Provenance: formalization of a published result. Source: arXiv:2611.38855 Example 3.1, Figure 2

The boolean adjacency function g3_edge : G3Vertex → G3Vertex → Bool evaluating to true on the 24 directed edges (s, a1), (s, a2), (a1, a3), (a2, a3), (a2, a4), (a3, x), (a4, x), (x, a5), (x, b4), (a5, c1), (c1, y), (c1, b4), (y, b3), (b4, z), (z, b1), (z, b2), (z, b5), (b5, c2), (c2, b2), (c2, b3), (b3, b1), (b2, bot), (b1, bot), (bot, bot), and false on all other pairs.
-/

/-- The boolean adjacency function of the arena G3. -/
def g3_edge (u v : G3Vertex) : Bool := match u, v with
  | G3Vertex.s, G3Vertex.a1 => true
  | G3Vertex.s, G3Vertex.a2 => true
  | G3Vertex.a1, G3Vertex.a3 => true
  | G3Vertex.a2, G3Vertex.a3 => true
  | G3Vertex.a2, G3Vertex.a4 => true
  | G3Vertex.a3, G3Vertex.x => true
  | G3Vertex.a4, G3Vertex.x => true
  | G3Vertex.x, G3Vertex.a5 => true
  | G3Vertex.x, G3Vertex.b4 => true
  | G3Vertex.a5, G3Vertex.c1 => true
  | G3Vertex.c1, G3Vertex.y => true
  | G3Vertex.c1, G3Vertex.b4 => true
  | G3Vertex.y, G3Vertex.b3 => true
  | G3Vertex.b4, G3Vertex.z => true
  | G3Vertex.z, G3Vertex.b1 => true
  | G3Vertex.z, G3Vertex.b2 => true
  | G3Vertex.z, G3Vertex.b5 => true
  | G3Vertex.b5, G3Vertex.c2 => true
  | G3Vertex.c2, G3Vertex.b2 => true
  | G3Vertex.c2, G3Vertex.b3 => true
  | G3Vertex.b3, G3Vertex.b1 => true
  | G3Vertex.b2, G3Vertex.bot => true
  | G3Vertex.b1, G3Vertex.bot => true
  | G3Vertex.bot, G3Vertex.bot => true
  | _, _ => false
