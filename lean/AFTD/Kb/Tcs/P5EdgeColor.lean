import AFTD.Prelude
import AFTD.Kb.Tcs.P5TriangleColor
import AFTD.Kb.Tcs.P5TriangleColorComm

/-!
# p5_edge_color

Topic: combinatorics   Node: 8a1d9e6851b7

Provenance: formalization of a published result. Source: arXiv:2612.51107 Section 2.3

The colour of an edge represented as an element e of the graph's edge set (SimpleGraph.pathGraph 5).edgeSet under a block assignment f : Fin 5 → Fin 3, obtained by lifting the symmetric 3-block triangle colouring to the unordered pair of endpoints e.val.
-/

/-- The edge colour of an edge in (SimpleGraph.pathGraph 5).edgeSet under a block assignment. -/
def p5_edge_color (f : Fin 5 → Fin 3) (e : (SimpleGraph.pathGraph 5).edgeSet) : Fin 4 := Sym2.lift ⟨fun u v => p5_triangle_color (f u) (f v), fun u v => p5_triangle_color_comm (f u) (f v)⟩ e.val
