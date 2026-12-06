import AFTD.Prelude
import AFTD.Kb.Tcs.D3Vertex
import AFTD.Kb.Tcs.D3VertexProto

/-!
# d3_color_e

Topic: graphs   Node: ed32d7f1eae2

Provenance: formalization of a published result. Source: arXiv:2612.05704 Section 3.1

The arc coloring d3_color_e φE p on D3Vertex p mapping each pair of vertices u and v to φE (d3_vertex_proto p u) (d3_vertex_proto p v).
-/

/-- Arc coloring of D_3(T, p) -/
def d3_color_e {C : Type*} (φE : Fin 3 → Fin 3 → C) (p : ℕ) : D3Vertex p → D3Vertex p → C := fun u v => φE (d3_vertex_proto p u) (d3_vertex_proto p v)
