import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGlueAtRoot

/-!
# graph_glue_at_root_sanity

Topic: graphs   Node: 4582af853df1

Provenance: helper lemma. Sanity check of single-root graph gluing.

Gluing two two-vertex complete graphs at root zero keeps the edge in the first graph, joins its zero to the surviving vertex of the second graph, and does not join the other first-graph vertex to that second-graph vertex.
-/

theorem graph_glue_at_root_sanity :
    (graph_glue_at_root (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0).Adj
      (Sum.inl 0) (Sum.inl 1) ∧
    (graph_glue_at_root (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0).Adj
      (Sum.inl 0) (Sum.inr (⟨1, by decide⟩ : {w : Fin 2 // w ≠ 0})) ∧
    ¬ (graph_glue_at_root (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0).Adj
      (Sum.inl 1) (Sum.inr (⟨1, by decide⟩ : {w : Fin 2 // w ≠ 0})) := by
  constructor
  · simp [graph_glue_at_root, SimpleGraph.fromRel_adj]
  constructor
  · simp [graph_glue_at_root, SimpleGraph.fromRel_adj]
  · simp [graph_glue_at_root, SimpleGraph.fromRel_adj]
