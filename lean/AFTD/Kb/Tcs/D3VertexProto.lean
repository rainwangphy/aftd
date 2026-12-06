import AFTD.Prelude
import AFTD.Kb.Tcs.D3Vertex

/-!
# d3_vertex_proto

Topic: graphs   Node: ba93c69bd211

Provenance: formalization of a published result. Source: arXiv:2612.05704 Section 3.1

Given a natural number p, d3_vertex_proto p is the function from D3Vertex p to Fin 3 mapping a1 j to 0, b1 m to 2, a2 l to 1, b2 m to 2, c to 2, and d to 0.
-/

/-- Prototype of each vertex in D_3(T, p) -/
def d3_vertex_proto (p : ℕ) : D3Vertex p → Fin 3
  | .a1 _ => 0
  | .b1 _ => 2
  | .a2 _ => 1
  | .b2 _ => 2
  | .c    => 2
  | .d    => 0
