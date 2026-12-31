import AFTD.Prelude
import AFTD.Kb.Tcs.OneVertexGluing

/-!
# one_vertex_gluing_is_bipartite

Topic: graphs   Node: 14460849628e

Provenance: formalization of a published result. Source: arXiv:2612.43846, Section 1

If $H$ is a bipartite simple graph and $v^*$ is a vertex of $H$, then the one-vertex gluing of two copies of $H$ at $v^*$ is bipartite.
-/

/-- The one-vertex gluing of two copies of a bipartite graph at any root vertex is bipartite. -/
theorem one_vertex_gluing_is_bipartite {V : Type*} (H : SimpleGraph V) (v_star : V)
    (hH : H.IsBipartite) : (one_vertex_gluing H v_star).IsBipartite := by
  rcases hH with ⟨c⟩
  refine ⟨SimpleGraph.Coloring.mk
    (fun x : V ⊕ {v : V // v ≠ v_star} =>
      match x with
      | Sum.inl u => c u
      | Sum.inr w => c w.1) ?_⟩
  intro x y h
  rcases x with u | ⟨w, hw⟩ <;> rcases y with u' | ⟨w', hw'⟩
  · exact c.valid h
  · rw [h.1]
    exact c.valid h.2
  · rw [h.1]
    exact (c.valid h.2).symm
  · exact c.valid h
