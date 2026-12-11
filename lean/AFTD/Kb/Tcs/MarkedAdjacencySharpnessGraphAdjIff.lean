import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedAdjacencySharpnessGraph

/-!
# marked_adjacency_sharpness_graph_adj_iff

Topic: graphs   Node: 9da61b9ba7e9

Provenance: helper lemma. sanity lemma for marked_adjacency_sharpness_graph (arXiv:2612.10969, Theorem 4.1): symmetric description of adjacency

In `marked_adjacency_sharpness_graph` (the graph K_86 ∨ (K_{6,2,1} ∪ K_1) on `Fin 96`), u and v are adjacent iff u ≠ v and (u < 86, or v < 86, or both are below 95 and they are not both below 92 and not both in {92, 93}).
-/

theorem marked_adjacency_sharpness_graph_adj_iff (u v : Fin 96) :
    marked_adjacency_sharpness_graph.Adj u v ↔ u ≠ v ∧ (u.val < 86 ∨ v.val < 86 ∨
      (u.val < 95 ∧ v.val < 95 ∧ ¬ (u.val < 92 ∧ v.val < 92) ∧
        ¬ (92 ≤ u.val ∧ u.val < 94 ∧ 92 ≤ v.val ∧ v.val < 94))) := by
  simp only [marked_adjacency_sharpness_graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, h2⟩; refine ⟨h, ?_⟩; omega
  · rintro ⟨h, h2⟩; refine ⟨h, ?_⟩
    have : u.val ≠ v.val := fun e => h (Fin.ext e)
    omega
