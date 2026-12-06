import AFTD.Prelude
import AFTD.Kb.Tcs.D3OrientedGraph
import AFTD.Kb.Tcs.DigraphIsOriented
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.D3VertexProto
import AFTD.Kb.Tcs.D3Vertex
import AFTD.Kb.Tcs.D3UndirectedAdj

/-!
# d3_is_oriented

Topic: graphs   Node: cb7bb7942098

Provenance: helper lemma. arXiv:2612.05704 Section 3.1

For any tournament T on Fin 3 and any natural number p, the digraph d3_oriented_graph T p is oriented (digraph_is_oriented).
-/

/-- D_3(T, p) is an oriented graph -/
theorem d3_is_oriented (T : Digraph (Fin 3)) (hT : digraph_is_tournament T) (p : ℕ) : digraph_is_oriented (d3_oriented_graph T p) := by
  intro u v huv hvu
  dsimp [d3_oriented_graph] at huv hvu
  obtain ⟨-, h1⟩ := huv
  obtain ⟨-, h2⟩ := hvu
  obtain ⟨h_loop, h_anti⟩ := hT
  by_cases heq : d3_vertex_proto p u = d3_vertex_proto p v
  · rw [heq] at h1
    exact h_loop _ h1
  · exact (h_anti _ _ heq).mp h1 h2
