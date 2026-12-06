import AFTD.Prelude
import AFTD.Kb.Tcs.D3Vertex

/-!
# d3_undirected_adj

Topic: graphs   Node: 1a99190ffc15

Provenance: formalization of a published result. Source: arXiv:2612.05704 Section 3.1

For a natural number p, d3_undirected_adj p is the symmetric binary relation on D3Vertex p where: a1 j and b1 m are adjacent iff m.val < j.val; a2 l and b2 m are adjacent iff m.val < l.val; every a1 is adjacent to every a2 and b2; every b1 is adjacent to every a2; a1 j is adjacent to c iff j.val = 4; every a2 is adjacent to c; c is adjacent to d; d is adjacent to a2 l iff l.val + 1 = (2 * p - 6) / 5; and all other pairs are not adjacent.
-/

/-- Underlying undirected adjacency in D_3(T, p) -/
def d3_undirected_adj (p : ℕ) : D3Vertex p → D3Vertex p → Prop
  | .a1 j, .b1 m => m.val < j.val
  | .b1 m, .a1 j => m.val < j.val
  | .a2 l, .b2 m => m.val < l.val
  | .b2 m, .a2 l => m.val < l.val
  | .a1 _, .a2 _ => True
  | .a2 _, .a1 _ => True
  | .a1 _, .b2 _ => True
  | .b2 _, .a1 _ => True
  | .b1 _, .a2 _ => True
  | .a2 _, .b1 _ => True
  | .a1 j, .c    => j.val = 4
  | .c,    .a1 j => j.val = 4
  | .a2 _, .c    => True
  | .c,    .a2 _ => True
  | .d,    .c    => True
  | .c,    .d    => True
  | .d,    .a2 l => l.val + 1 = (2 * p - 6) / 5
  | .a2 l, .d    => l.val + 1 = (2 * p - 6) / 5
  | _,     _     => False
