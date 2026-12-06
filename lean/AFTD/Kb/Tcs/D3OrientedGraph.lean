import AFTD.Prelude
import AFTD.Kb.Tcs.D3Vertex
import AFTD.Kb.Tcs.D3VertexProto
import AFTD.Kb.Tcs.D3UndirectedAdj

/-!
# d3_oriented_graph

Topic: graphs   Node: c9541935f8cc

Provenance: formalization of a published result. Source: arXiv:2612.05704 Section 3.1

The oriented graph d3_oriented_graph T p is the Digraph on vertex type D3Vertex p whose adjacency relation relates u and v if and only if d3_undirected_adj p u v holds and T.Adj (d3_vertex_proto p u) (d3_vertex_proto p v) holds.
-/

/-- The oriented graph D_3(T, p) -/
def d3_oriented_graph (T : Digraph (Fin 3)) (p : ℕ) : Digraph (D3Vertex p) where Adj u v := d3_undirected_adj p u v ∧ T.Adj (d3_vertex_proto p u) (d3_vertex_proto p v)
