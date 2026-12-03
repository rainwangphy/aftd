import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGlueRightVertex

/-!
# graph_glue_right_vertex_sanity

Topic: graphs   Node: ece68b931241

Provenance: helper lemma. Connectivity structure of a one-root graph gluing, for arXiv:2612.00029, Conjecture 1.

The right root maps to the left root and a nonroot maps to its right copy.
-/

theorem graph_glue_right_vertex_sanity :
  graph_glue_right_vertex (3 : ℕ) 1 1 = Sum.inl 3 ∧
    graph_glue_right_vertex (3 : ℕ) 1 2 = Sum.inr ⟨2, by decide⟩ := by
  simp [graph_glue_right_vertex]
